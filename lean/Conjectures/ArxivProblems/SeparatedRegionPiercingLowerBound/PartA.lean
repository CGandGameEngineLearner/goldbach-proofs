import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Order.PiLex
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Archimedean.Real.Basic

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X B : Type} {j : ℕ} {U : Finset X}
variable (E : B → Finset X) (w : B → ℝ) (H : Finset B)

def degree (x : X) := ∑ a ∈ H with x ∈ E a, w a
def joint (x y : X) := ∑ a ∈ H with x ∈ E a ∧ y ∈ E a, w a
def avoids (I : Finset X) := ∀ a ∈ H, ¬ E a ⊆ I

structure uniform (U : Finset X) (j : ℕ) : Prop where
  inside : ∀ a ∈ H, E a ⊆ U
  size : ∀ a ∈ H, (E a).card = j

structure bounded (U : Finset X) (j : ℕ) (D δ η : ℝ) : Prop extends uniform E H U j where
  nonneg : ∀ a ∈ H, 0 ≤ w a
  high : δ * U.card * D ≤ ∑ a ∈ H, w a
  cap : ∀ x, degree E w H x ≤ D
  pairs : ∀ x y, x ≠ y → joint E w H x y ≤ η * D

lemma double_count (W : Finset X) :
    ∑ x ∈ W, degree E w H x = ∑ a ∈ H, ((W ∩ E a).card : ℝ) * w a := by
  simp only [degree,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter (p:=fun x => x ∈ E a) (f:=fun _ => w a),
    filter_mem_eq_inter,sum_const,nsmul_eq_mul]

lemma incidences (ok : uniform E H U j) :
    ∑ x ∈ U, degree E w H x = (j : ℝ) * ∑ a ∈ H, w a := by
  rw [double_count,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [inter_eq_right.mpr (ok.inside a ha),ok.size a ha]

lemma control (W : Finset X) {D : ℝ} (cap : ∀ x, degree E w H x ≤ D) :
    (∑ x ∈ W, degree E w H x) ≤ W.card * D := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=W) (fun x _ => cap x)

lemma total_bound (ok : uniform E H U j) (nonneg : ∀ a ∈ H, 0 ≤ w a)
    (hj : 1 ≤ j) {D : ℝ} (cap : ∀ x, degree E w H x ≤ D) :
    ∑ a ∈ H, w a ≤ U.card * D := by
  have le := control E w H U cap
  rw [incidences _ _ _ ok] at le
  exact le_trans (le_mul_of_one_le_left (sum_nonneg nonneg) (by exact_mod_cast hj)) le

def leftOver (P : Finset X) := H.filter fun a => Disjoint P (E a)

lemma loss (P : Finset X) (nonneg : ∀ a ∈ H, 0 ≤ w a) :
    ∑ a ∈ H, w a ≤ (∑ a ∈ leftOver E H P, w a) + ∑ x ∈ P, degree E w H x := by
  rw [leftOver,sum_filter,double_count,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (nonneg a ha))
  rename_i h
  rw [zero_add]
  have ge : 1 ≤ (P ∩ E a).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  exact le_mul_of_one_le_left (nonneg a ha) (by exact_mod_cast ge)

variable {D δ η : ℝ}

lemma usable (ok : bounded E w H U j D δ η) (P : Finset X)
    (few : (P.card : ℝ) ≤ δ * U.card / 2) (pos : 0 < D) :
    δ * U.card * D / 2 ≤ ∑ a ∈ leftOver E H P, w a := by
  have le := mul_le_mul_of_nonneg_right few pos.le
  linarith [ok.high,loss E w H P ok.nonneg,control E w H P ok.cap]

lemma pivot (ok : bounded E w H U j D δ η) (P : Finset X)
    (few : (P.card : ℝ) ≤ δ * U.card / 2) (pos : 0 < D) (hd : 0 < δ) (hj : 1 ≤ j)
    (non : U.Nonempty) : ∃ x ∈ U, x ∉ P ∧ δ * D / 2 ≤ degree E w (leftOver E H P) x := by
  let J := leftOver E H P
  have sub : J ⊆ H := filter_subset _ _
  have well : uniform E J U j :=
    ⟨fun a ha => ok.inside a (sub ha),fun a ha => ok.size a (sub ha)⟩
  obtain ⟨x,hx,best⟩ := exists_max_image U (degree E w J) non
  have cap := sum_le_sum (s:=U) best
  rw [incidences _ _ _ well,sum_const,nsmul_eq_mul] at cap
  have lower := usable _ _ _ ok P few pos
  have ge : δ * D / 2 ≤ degree E w J x := by
    have n : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr non
    apply le_of_mul_le_mul_left _ n
    have l := le_mul_of_one_le_left (sum_nonneg (s:=J) (fun a h => ok.nonneg a (sub h)))
      (show (1 : ℝ) ≤ j by exact_mod_cast hj)
    exact le_trans (by convert! lower using 1; ring) (l.trans cap)
  refine ⟨x,hx,?_,ge⟩
  intro inP
  have empty : J.filter (fun a => x ∈ E a) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hJ,hx'⟩ := mem_filter.mp ha
    exact disjoint_left.mp (mem_filter.mp hJ).2 inP hx'
  have le : δ*D/2 ≤ 0 := by simpa only [degree,empty,sum_empty] using ge
  exact (by positivity : 0 < δ*D/2).not_ge le

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X B : Type} {j : ℕ} {U Y P : Finset X}
variable (E : B → Finset X) (w : B → ℝ) (H : Finset B)

def remEdge (a : B × X) := (E a.1).erase a.2
def carry (w : B → ℝ) (a : B × X) := w a.1
def addSet (x : X) := (H.filter fun a => x ∈ E a).image (fun a => (a,x))

structure recorded (Y : Finset X) (A : Finset (B × X)) : Prop where
  origin : ∀ p ∈ A, p.1 ∈ H
  site : ∀ p ∈ A, p.2 ∈ Y
  meets : ∀ p ∈ A, p.2 ∈ E p.1
  once : Set.InjOn (@Prod.fst B X) (A : Set (B × X))

variable {A : Finset (B × X)} {x : X}

lemma mem_add {p : B × X} :
    p ∈ addSet E H x ↔ p.1 ∈ H ∧ x ∈ E p.1 ∧ p.2 = x := by
  rcases p with ⟨a,y⟩
  simp [addSet,and_assoc,eq_comm]

lemma rem_uniform (rank : uniform E H U (j+1)) (ok : recorded E H Y A) :
    uniform (remEdge E) A U j := by
  constructor
  · exact fun a ha => (erase_subset _ _).trans (rank.inside _ (ok.origin a ha))
  intro a ha
  rw [remEdge,card_erase_of_mem (ok.meets a ha),rank.size _ (ok.origin a ha)]
  omega

lemma rem_nonneg (non : ∀ a ∈ H, 0 ≤ w a) (ok : recorded E H Y A) :
    ∀ p ∈ A, 0 ≤ carry w p := fun p hp => non _ (ok.origin p hp)

lemma rem_avoids (ok : recorded E H Y A) {I : Finset X} (ind : avoids E H I)
    (yes : Y ⊆ I) : avoids (remEdge E) A I := by
  intro a ha sub
  apply ind a.1 (ok.origin _ ha)
  intro z hz
  by_cases eq : z = a.2
  · exact eq.symm ▸ yes (ok.site _ ha)
  exact sub (mem_erase.mpr ⟨eq,hz⟩)

lemma rem_joint (non : ∀ a ∈ H, 0 ≤ w a) (ok : recorded E H Y A) (a b : X) :
    joint (remEdge E) (carry w) A a b ≤ joint E w H a b := by
  let S := A.filter fun p => a ∈ remEdge E p ∧ b ∈ remEdge E p
  have sub : S.image Prod.fst ⊆ H.filter fun i => a ∈ E i ∧ b ∈ E i := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨h,x',y'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ok.origin p h,mem_of_mem_erase x',mem_of_mem_erase y'⟩
  have le := sum_le_sum_of_subset_of_nonneg sub (f:=w)
    (fun i hi _ => non i (mem_filter.mp hi).1)
  have one : Set.InjOn (@Prod.fst B X) (S : Set (B × X)) := ok.once.mono (show S ⊆ A from filter_subset _ _)
  rw [sum_image one] at le
  exact le

lemma add_mass (x : X) : ∑ a ∈ addSet E H x, carry w a = degree E w H x := by
  rw [addSet,sum_image]
  · rfl
  exact fun _ _ _ _ eq => (Prod.mk.inj eq).1

lemma add_degree (x y : X) (neq : y ≠ x) :
    degree (remEdge E) (carry w) (addSet E H x) y = joint E w H x y := by
  have eq : (addSet E H x).filter (fun a => y ∈ remEdge E a) =
      (H.filter fun a => x ∈ E a ∧ y ∈ E a).image (fun a => (a,x)) := by
    ext p
    rcases p with ⟨a,t⟩
    by_cases h : t = x
    · subst t; simp [addSet,remEdge,neq,and_assoc]
    simp [addSet,remEdge,Ne.symm h]
  rw [degree,eq,sum_image]
  · rfl
  exact fun _ _ _ _ e => (Prod.mk.inj e).1

lemma no_collision (ok : recorded E H Y A) (sub : Y ⊆ P)
    {a b : B × X} (ha : a ∈ A) (hb : b ∈ addSet E (leftOver E H P) x) :
    a.1 ≠ b.1 := by
  intro eq
  have dis := (mem_filter.mp ((mem_add _ _).mp hb).1).2
  exact disjoint_left.mp dis (sub (ok.site _ ha)) (eq ▸ ok.meets _ ha)

theorem record_more (ok : recorded E H Y A) (sub : Y ⊆ P) (x : X) :
    recorded E H (insert x Y) (A ∪ addSet E (leftOver E H P) x) := by
  constructor
  · intro p hp
    rcases mem_union.mp hp with old | new
    · exact ok.origin p old
    exact (mem_filter.mp ((mem_add _ _).mp new).1).1
  · intro p hp
    rcases mem_union.mp hp with old | new
    · exact mem_insert_of_mem (ok.site p old)
    exact mem_insert.mpr (.inl ((mem_add _ _).mp new).2.2)
  · intro p hp
    rcases mem_union.mp hp with old | new
    · exact ok.meets p old
    obtain ⟨_,use,eq⟩ := (mem_add _ _).mp new
    rwa [eq]
  intro p hp a ha eq
  rcases mem_union.mp hp with old|new <;> rcases mem_union.mp ha with prev|addition
  · exact ok.once old prev eq
  · exact (no_collision _ _ ok sub old addition eq).elim
  · exact (no_collision _ _ ok sub prev new eq.symm).elim
  exact Prod.ext eq (((mem_add _ _).mp new).2.2.trans ((mem_add _ _).mp addition).2.2.symm)

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X B : Type} {j : ℕ} {U P Y : Finset X} {A : Finset (B × X)}
variable {D δ η t : ℝ} (E : B → Finset X) (w : B → ℝ) (H : Finset B)

def hot (U : Finset X) (A : Finset (B × X)) (t : ℝ) :=
  U.filter fun x => t ≤ degree (remEdge E) (carry w) A x

def fresh (U P : Finset X) (A : Finset (B × X)) (t : ℝ) :=
  leftOver E H (P ∪ hot E w U A t)

lemma blank (L : Finset B) (x y : X)
    (out : ∀ a ∈ L, y ∉ (E a).erase x) :
    degree (remEdge E) (carry w) (addSet E L x) y = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨hit,yes⟩ := mem_filter.mp hp
  obtain ⟨hL,_,eq⟩ := (mem_add _ _).mp hit
  unfold remEdge at yes
  rw [eq] at yes
  exact (out _ hL yes).elim

lemma room_left (ok : bounded E w H U j D δ η)
    (small : η*D ≤ t) (cap : ∀ x, degree (remEdge E) (carry w) A x ≤ 2*t)
    (x y : X) (P : Finset X) :
    degree (remEdge E) (carry w) A y +
      degree (remEdge E) (carry w) (addSet E (fresh E w H U P A t) x) y ≤ 2*t := by
  let L := fresh E w H U P A t
  have sub : L ⊆ H := filter_subset _ _
  by_cases cold : y ∈ U ∧ y ∉ hot E w U A t ∧ y ≠ x
  · have le : degree (remEdge E) (carry w) A y < t := by
      by_contra! ge
      exact cold.2.1 (mem_filter.mpr ⟨cold.1,ge⟩)
    rw [add_degree _ _ _ _ _ cold.2.2]
    have upper : joint E w L x y ≤ joint E w H x y := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset_filter _ sub
      exact fun _ h _ => ok.nonneg _ (mem_filter.mp h).1
    linarith [upper.trans ((ok.pairs x y cold.2.2.symm).trans small)]
  have free (a) (ha : a ∈ L) : y ∉ (E a).erase x := by
    intro hy
    obtain ⟨ne,hy'⟩ := mem_erase.mp hy
    apply cold
    exact ⟨ok.inside a (sub ha) hy',
      fun hit => disjoint_left.mp (mem_filter.mp ha).2 (mem_union_right _ hit) hy',ne⟩
  rw [blank _ _ L x y free,add_zero]
  exact cap y

structure state (U P Y : Finset X) (A : Finset (B × X)) (D δ t : ℝ) : Prop where
  asked : P ⊆ U
  chosen : Y ⊆ P
  log : recorded E H Y A
  mass : Y.card * (δ*D/2) ≤ ∑ a ∈ A, carry w a
  cap : ∀ x, degree (remEdge E) (carry w) A x ≤ 2*t

lemma initial (U : Finset X) (D δ : ℝ) (ht : 0 ≤ t) :
    state E w H U ∅ ∅ ∅ D δ t := by
  refine ⟨empty_subset _,empty_subset _,?_,by simp,?_⟩
  · exact ⟨by simp,by simp,by simp,by simp⟩
  intro x
  simp [degree,ht]

theorem decline (st : state E w H U P Y A D δ t) {x} (hx : x ∈ U) :
    state E w H U (insert x P) Y A D δ t :=
  ⟨insert_subset hx st.asked,st.chosen.trans (subset_insert _ _),st.log,st.mass,st.cap⟩

theorem accept (ok : bounded E w H U j D δ η)
    (small : η*D ≤ t) (st : state E w H U P Y A D δ t) {x} (hx : x ∈ U) (new : x ∉ P)
    (best : δ*D/2 ≤ degree E w (fresh E w H U P A t) x) :
    state E w H U (insert x P) (insert x Y) (A ∪ addSet E (fresh E w H U P A t) x) D δ t := by
  let L := fresh E w H U P A t
  have sub : Y ⊆ P ∪ hot E w U A t := st.chosen.trans subset_union_left
  have sep : Disjoint A (addSet E L x) :=
    disjoint_left.mpr fun _ a b => no_collision _ _ st.log sub a b rfl
  refine ⟨insert_subset hx st.asked,insert_subset_insert x st.chosen,
    record_more _ _ st.log sub x,?_,?_⟩
  · rw [card_insert_of_notMem (show x ∉ Y from fun h => new (st.chosen h)),
      Nat.cast_succ,add_mul,one_mul,sum_union sep,add_mass]
    exact add_le_add st.mass best
  intro y
  rw [degree,filter_union,sum_union (sep.mono (filter_subset _ _) (filter_subset _ _))]
  exact room_left _ _ _ ok small st.cap x y P

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {δ ρ D : ℝ}

def next (j : ℕ) (δ : ℝ) := δ/(8*((j:ℝ)+1))
def share (δ ρ : ℝ) := δ^2*ρ/32

def reduction : ℕ → ℝ → ℝ
  | 0, δ => δ
  | j+1, δ => reduction j (next j δ)

def tolerance : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1/2
  | j+1, δ, ρ => 2 * share δ ρ * tolerance j (next j δ) ρ

lemma down (j : ℕ) (hd : 0 < δ) : 0 < next j δ ∧ next j δ ≤ δ/8 := by
  unfold next
  constructor
  · positivity
  exact div_le_div_of_nonneg_left hd.le (by norm_num) (by
    have : (0:ℝ) ≤ j := by positivity
    linarith)

lemma step_cap (j : ℕ) (hd : 0 < δ) (small : δ ≤ 1/2) : next j δ ≤ 1/2 :=
  (down j hd).2.trans (by linarith)

theorem decrease (j : ℕ) (hd : 0 < δ) : 0 < reduction j δ ∧ reduction j δ ≤ δ := by
  induction j generalizing δ with
  | zero => exact ⟨hd,le_rfl⟩
  | succ j ih =>
    obtain ⟨pos,le⟩ := down j hd
    exact ⟨(ih pos).1,(ih pos).2.trans (le.trans (by linarith))⟩

theorem saving (j : ℕ) (hd : 0 < δ) : reduction (j+1) δ ≤ δ/8 :=
  (decrease _ (down j hd).1).2.trans (down j hd).2

lemma share_cap (hd : 0 < δ) (small : δ ≤ 1/2) (hr : 0 < ρ) (tiny : ρ ≤ 1/2) :
    0 < share δ ρ ∧ share δ ρ ≤ 1/2 := by
  unfold share
  constructor
  · positivity
  have h : δ^2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left tiny (sq_nonneg δ)]

theorem tolerance_le (j : ℕ) (hd : 0 < δ) (small : δ ≤ 1/2) (hr : 0 < ρ) (tiny : ρ ≤ 1/2) :
    0 < tolerance j δ ρ ∧ tolerance j δ ρ ≤ 1/2 := by
  induction j generalizing δ with
  | zero => norm_num [tolerance]
  | succ j ih =>
    obtain ⟨lo,hi⟩ := ih (down j hd).1 (step_cap j hd small)
    obtain ⟨pos,cap⟩ := share_cap hd small hr tiny
    rw [tolerance]
    exact ⟨by positivity,le_trans (mul_le_mul_of_nonneg_left hi (by positivity)) (by linarith)⟩

theorem threshold (j : ℕ) (hd : 0 < δ) (small : δ ≤ 1/2) (hr : 0 < ρ) (tiny : ρ ≤ 1/2)
    (pos : 0 < D) : tolerance (j+1) δ ρ * D ≤ share δ ρ * D := by
  apply mul_le_mul_of_nonneg_right _ pos.le
  rw [tolerance]
  have le := (tolerance_le j (down j hd).1 (step_cap j hd small) hr tiny).2
  have sat := (share_cap hd small hr tiny).1
  exact le_trans (mul_le_mul_of_nonneg_left le (by positivity)) (by linarith)

theorem room {b n : ℕ} (hd : 0 < δ) (small : δ ≤ 1/2) (hr : 0 < ρ) (tiny : ρ ≤ 1/2)
    (pos : 0 < D) (bill : b*(δ*D/2) ≤ n * (2*(share δ ρ * D))) :
    (b:ℝ) ≤ ρ*n ∧ (b:ℝ) ≤ δ*n/8 := by
  have common : (b:ℝ) ≤ δ*ρ*n/8 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < δ*D/2)
    exact bill.trans_eq (by unfold share; ring)
  constructor
  · apply common.trans
    nlinarith [mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ ρ*n)]
  apply common.trans
  nlinarith [mul_le_mul_of_nonneg_right tiny (by positivity : 0 ≤ δ*n)]

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X B : Type} {j : ℕ} {U P Y : Finset X} {A : Finset (B × X)}
variable {D δ ρ η t : ℝ} (E : B → Finset X) (w : B → ℝ) (H : Finset B)

lemma saturated (rk : uniform (remEdge E) A U (j+1)) (non : ∀ a ∈ A, 0 ≤ carry w a)
    (ht : 0 < t) (many : δ * U.card / 4 ≤ (hot E w U A t).card) :
    next j δ * U.card * (2*t) ≤ ∑ a ∈ A, carry w a := by
  let S := hot E w U A t
  let v := degree (remEdge E) (carry w) A
  have cost : S.card * t ≤ ∑ x ∈ S, v x := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=S) (f:=fun _ => t) (g:=v)
      (fun x h => (mem_filter.mp h).2)
  have sub : S ⊆ U := filter_subset _ _
  have cmp := sum_le_sum_of_subset_of_nonneg (f:=v) sub (fun x _ _ =>
    sum_nonneg (fun a ha => non a (mem_filter.mp ha).1))
  unfold v at cmp
  rw [incidences _ _ _ rk,Nat.cast_succ] at cmp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
  apply le_trans _ (cost.trans cmp)
  have le := mul_le_mul_of_nonneg_right many ht.le
  apply le_trans _ le
  apply le_of_eq
  unfold next
  field_simp
  ring

lemma budget (ok : bounded E w H U (j+2) D δ η)
    (hd : 0 < δ) (small : δ ≤ 1/2) (hr : 0 < ρ) (tiny : ρ ≤ 1/2) (pos : 0 < D)
    (st : state E w H U P Y A D δ (share δ ρ * D)) :
    (Y.card:ℝ) ≤ ρ*U.card ∧ (Y.card:ℝ) ≤ δ*U.card/8 :=
  room hd small hr tiny pos (st.mass.trans
    (total_bound _ _ _ (rem_uniform _ _ ok.touniform st.log)
      (rem_nonneg _ _ _ ok.nonneg st.log) (Nat.succ_pos _) st.cap))

theorem reduce_rank (ok : bounded E w H U (j+2) D δ (tolerance (j+1) δ ρ))
    (hd : 0 < δ) (hr : 0 < ρ) (pos : 0 < D)
    (st : state E w H U P Y A D δ (share δ ρ * D))
    (many : δ * U.card / 4 ≤ (hot E w U A (share δ ρ * D)).card) :
    bounded (remEdge E) (carry w) A U (j+1) (2*(share δ ρ * D))
      (next j δ) (tolerance j (next j δ) ρ) := by
  have rk := rem_uniform _ _ ok.touniform st.log
  have non := rem_nonneg _ _ _ ok.nonneg st.log
  have ht : 0 < share δ ρ * D := by unfold share; positivity
  refine ⟨rk,non,saturated _ _ rk non ht many,st.cap,?_⟩
  intro x y ne
  apply (rem_joint _ _ _ ok.nonneg st.log x y).trans
  exact (ok.pairs x y ne).trans_eq (by rw [tolerance]; ring)

theorem query (ok : bounded E w H U (j+2) D δ η) (pos : 0 < D) (hd : 0 < δ)
    (asked : (P.card:ℝ) < δ * U.card / 4)
    (cold : ((hot E w U A t).card:ℝ) < δ * U.card / 4) :
    ∃ x ∈ U, x ∉ P ∧ δ * D / 2 ≤ degree E w (fresh E w H U P A t) x := by
  have non : U.Nonempty := by
    by_contra! empty
    simp [empty] at asked
    exact (by positivity : (0:ℝ) ≤ P.card).not_gt asked
  let S := hot E w U A t
  have few : ((P ∪ S).card:ℝ) ≤ δ * U.card/2 := by
    have count : ((P ∪ S).card : ℝ) ≤ (P.card:ℝ) + S.card := by exact_mod_cast card_union_le P S
    change (S.card:ℝ) < _ at cold
    linarith
  obtain ⟨x,hx,notIn,ge⟩ := pivot _ _ _ ok (P ∪ S) few pos hd (by omega) non
  exact ⟨x,hx,fun hx' => notIn (mem_union_left _ hx'),ge⟩

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {U P Y S : Finset X} {x : X} {ρ : ℝ}

def records (U : Finset X) (ρ : ℝ) :=
  U.powerset.filter fun S => (S.card : ℝ) ≤ ρ * U.card

def follows (P Y S : Finset X) := ∀ y ∈ P, y ∈ S ↔ y ∈ Y

def candidates (U : Finset X) (ρ : ℝ) (P Y : Finset X) :=
  (records U ρ).filter (follows P Y)

lemma least (sub : P ⊆ U) (yes : Y ⊆ P) (size : (Y.card:ℝ) ≤ ρ*U.card) :
    1 ≤ (candidates U ρ P Y).card :=
  card_pos.mpr ⟨Y,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr (yes.trans sub),size⟩,fun _ _ => Iff.rfl⟩⟩

lemma yes_branch (free : x ∉ P) :
    follows (insert x P) (insert x Y) S ↔ follows P Y S ∧ x ∈ S := by
  constructor
  · intro h
    refine ⟨?_,(h x (mem_insert_self _ _)).mpr (mem_insert_self _ _)⟩
    intro y hy
    have ne : y ≠ x := fun eq => free (eq ▸ hy)
    simpa only [mem_insert,ne,false_or] using h y (mem_insert_of_mem hy)
  rintro ⟨h,yes⟩ y hy
  rcases mem_insert.mp hy with rfl|inP
  · simp [yes]
  have ne : y ≠ x := fun eq => free (eq ▸ inP)
  simpa only [mem_insert,ne,false_or] using h y inP

lemma no_branch (free : x ∉ Y) :
    follows (insert x P) Y S ↔ follows P Y S ∧ x ∉ S := by
  constructor
  · intro h
    exact ⟨fun y hy => h y (mem_insert_of_mem hy),fun t => free ((h x (mem_insert_self _ _)).mp t)⟩
  rintro ⟨h,no⟩ y hy
  rcases mem_insert.mp hy with rfl|inP
  · simp [free,no]
  exact h _ inP

theorem split_records (U : Finset X) (ρ : ℝ) (yes : Y ⊆ P) (free : x ∉ P) :
    (candidates U ρ (insert x P) (insert x Y)).card +
    (candidates U ρ (insert x P) Y).card = (candidates U ρ P Y).card := by
  let Z := candidates U ρ P Y
  have y : candidates U ρ (insert x P) (insert x Y) = Z.filter (fun S => x ∈ S) := by
    ext S
    simp only [Z,candidates,mem_filter,yes_branch free,and_assoc]
  have n : candidates U ρ (insert x P) Y = Z.filter (fun S => x ∉ S) := by
    ext S
    have ne : x ∉ Y := fun h => free (yes h)
    simp only [Z,candidates,mem_filter,no_branch ne,and_assoc]
  rw [y,n]
  exact card_filter_add_card_filter_not _

def smallCover (U : Finset X) (gain : ℝ) (goal : Finset X → Prop) (count : ℕ) :=
  ∃ C : Finset (Finset X), C.card ≤ count ∧
    (∀ W ∈ C, W ⊆ U ∧ (W.card:ℝ) ≤ (1-gain)*U.card) ∧
    ∀ I ⊆ U, goal I → ∃ W ∈ C, I ⊆ W

variable {gain : ℝ} {b c : ℕ} {f g k : Finset X → Prop}

lemma one_cover (W : Finset X) (sub : W ⊆ U) (sz : (W.card:ℝ) ≤ (1-gain)*U.card)
    (pos : 1 ≤ b) (ok : ∀ I ⊆ U, f I → I ⊆ W) : smallCover U gain f b :=
  ⟨{W},by simpa using pos,by simpa using And.intro sub sz,
    fun I hI hi => ⟨W,mem_singleton_self _,ok I hI hi⟩⟩

lemma change_cover (a : smallCover U gain f b) (bc : b ≤ c)
    (imp : ∀ I, g I → f I) : smallCover U gain g c := by
  obtain ⟨C,sz,tiny,hit⟩ := a
  exact ⟨C,sz.trans bc,tiny,fun I sub hi => hit I sub (imp I hi)⟩

lemma combine (a : smallCover U gain f b) (d : smallCover U gain g c)
    (cases : ∀ I, k I → f I ∨ g I) : smallCover U gain k (b+c) := by
  obtain ⟨C,sz,tiny,hit⟩ := a
  obtain ⟨H,hz,little,met⟩ := d
  refine ⟨C ∪ H,(card_union_le _ _).trans (Nat.add_le_add sz hz),
    fun W hw => (mem_union.mp hw).elim (tiny W) (little W),?_⟩
  intro I sub hi
  rcases cases I hi with left|right
  · obtain ⟨W,hw,h⟩ := hit I sub left
    exact ⟨_,mem_union_left _ hw,h⟩
  obtain ⟨W,hw,h⟩ := met I sub right
  exact ⟨_,mem_union_right _ hw,h⟩

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X B : Type} {j : ℕ} {U P Y : Finset X} {A : Finset (B × X)}
variable {D δ ρ : ℝ} (E : B → Finset X) (w : B → ℝ) (H : Finset B)

def theoremAt (U : Finset X) (j : ℕ) (ρ : ℝ) :=
  ∀ (V : Type) (G : V → Finset X) (v : V → ℝ) (K : Finset V) (d g : ℝ),
    0 < d → 0 < g → g ≤ 1/2 → bounded G v K U (j+1) d g (tolerance j g ρ) →
      smallCover U (reduction j g) (avoids G K) ((records U ρ).card^(j+1))

def remaining (U P Y : Finset X) (j : ℕ) (δ ρ : ℝ) :=
  smallCover U (reduction (j+1) δ) (fun I => avoids E H I ∧ follows P Y I)
    ((candidates U ρ P Y).card * (records U ρ).card^(j+1))

lemma positive {ρ : ℝ} (hr : 0 < ρ) (U : Finset X) : 0 < (records U ρ).card := by
  have sz : ((∅ : Finset X).card:ℝ) ≤ ρ*U.card := by simp; positivity
  exact card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),sz⟩⟩

variable (ok : bounded E w H U (j+2) D δ (tolerance (j+1) δ ρ))
variable (hd : 0 < δ) (small : δ ≤ 1/2) (hr : 0 < ρ) (tiny : ρ ≤ 1/2) (pos : 0 < D)
variable (st : state E w H U P Y A D δ (share δ ρ * D))

include ok hd small hr tiny pos st

lemma many_asked (le : δ * U.card / 4 ≤ (P.card : ℝ)) : remaining E H U P Y j δ ρ := by
  obtain ⟨cost,sz⟩ := budget _ _ _ ok hd small hr tiny pos st
  have left := least st.asked st.chosen cost
  have num := positive hr U
  unfold remaining
  apply one_cover ((U \ P) ∪ Y) (union_subset sdiff_subset (st.chosen.trans st.asked)) _ (Nat.mul_pos left (pow_pos num _))
  · intro I sub h x hx
    by_cases hp : x ∈ P
    · exact mem_union_right _ ((h.2 _ hp).mp hx)
    exact mem_union_left _ (mem_sdiff.mpr ⟨sub hx,hp⟩)
  have le' : (((U \ P) ∪ Y).card:ℝ) ≤ ((U \ P).card:ℝ) + Y.card :=
    by exact_mod_cast card_union_le (U \ P) Y
  rw [card_sdiff_of_subset st.asked,Nat.cast_sub (card_le_card st.asked)] at le'
  linarith [mul_le_mul_of_nonneg_right (saving j hd) (show 0 ≤ (U.card:ℝ) by positivity)]

lemma many_hot (prior : theoremAt U j ρ)
    (le : δ * U.card / 4 ≤ (hot E w U A (share δ ρ * D)).card) :
    remaining E H U P Y j δ ρ := by
  have cap := reduce_rank _ _ _ ok hd hr pos st le
  have prev := prior _ _ _ _ _ _ (by unfold share; positivity)
    (down j hd).1 (step_cap j hd small) cap
  have cost := (budget _ _ _ ok hd small hr tiny pos st).1
  have left := least st.asked st.chosen cost
  unfold remaining
  rw [reduction]
  apply change_cover prev (Nat.le_mul_of_pos_left _ left)
  intro I h
  exact rem_avoids _ _ st.log h.1 (fun x hx => (h.2 _ (st.chosen hx)).mpr hx)

theorem descend (prior : theoremAt U j ρ) : remaining E H U P Y j δ ρ := by
  suffices proceed : ∀ n, ∀ (P Y : Finset X) (A : Finset (B × X)),
      U.card - P.card ≤ n → state E w H U P Y A D δ (share δ ρ*D) → remaining E H U P Y j δ ρ from
    proceed _ _ _ _ le_rfl st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Y A room now
    by_cases many : δ * U.card / 4 ≤ (P.card:ℝ)
    · exact many_asked _ _ _ ok hd small hr tiny pos now many
    by_cases filled : δ * U.card / 4 ≤ (hot E w U A (share δ ρ * D)).card
    · exact many_hot _ _ _ ok hd small hr tiny pos now prior filled
    obtain ⟨x,hx,new,high⟩ := query _ _ _ ok pos hd (lt_of_not_ge many) (lt_of_not_ge filled)
    have smaller : U.card - (insert x P).card < n := by
      have le := card_le_card (insert_subset hx now.asked)
      rw [card_insert_of_notMem new] at le ⊢
      omega
    have yes := ih _ smaller _ _ _ le_rfl
      (accept _ _ _ ok (threshold _ hd small hr tiny pos) now hx new high)
    have no := ih _ smaller _ _ _ le_rfl (decline _ _ _ now hx)
    unfold remaining at *
    rw [← split_records U ρ now.chosen new,add_mul]
    apply combine yes no
    intro I hi
    by_cases bit : x ∈ I
    · exact .inl ⟨hi.1,(yes_branch new).mpr ⟨hi.2,bit⟩⟩
    exact .inr ⟨hi.1,(no_branch (fun h => new (now.chosen h))).mpr ⟨hi.2,bit⟩⟩

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {ρ : ℝ}

lemma unary (U : Finset X) (hr : 0 < ρ) : theoremAt U 0 ρ := by
  intro B E w H D δ pos _ _ ok
  let F := H.biUnion E
  have sub : F ⊆ U := biUnion_subset.mpr ok.inside
  have rk : uniform E H F 1 := ⟨fun a ha => subset_biUnion_of_mem E ha,ok.size⟩
  have big := (ok.high.trans (total_bound _ _ _ rk ok.nonneg (by decide) ok.cap))
  have le := le_of_mul_le_mul_right big pos
  have count : ((U \ F).card:ℝ) ≤ (1-reduction 0 δ)*U.card := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),reduction]
    linarith
  refine one_cover (U \ F) sdiff_subset count (by simpa using positive hr U) ?_
  intro I inside ind x hx
  apply mem_sdiff.mpr
  refine ⟨inside hx,fun bad => ?_⟩
  obtain ⟨a,ha,hx'⟩ := mem_biUnion.mp bad
  apply ind a ha
  obtain ⟨y,eq⟩ := card_eq_one.mp (ok.size _ ha)
  rw [eq] at hx' ⊢
  rw [← mem_singleton.mp hx']
  exact singleton_subset_iff.mpr hx

theorem at_rank (U : Finset X) (j : ℕ) (hr : 0 < ρ) (tiny : ρ ≤ 1/2) :
    theoremAt U j ρ := by
  induction j with
  | zero => exact unary U hr
  | succ j ih =>
    intro B E w H D δ pos hd small ok
    have first := initial E w H U D δ (t:=share δ ρ*D) (by unfold share; positivity)
    have all := descend _ _ _ ok hd small hr tiny pos first ih
    unfold remaining at all
    have eq : candidates U ρ ∅ ∅ = records U ρ := by simp [candidates,follows]
    rw [eq,mul_comm,← pow_succ] at all
    exact change_cover all le_rfl (fun _ h => ⟨h,by simp [follows]⟩)

theorem shrink {B : Type} {U : Finset X} {j : ℕ} {D δ : ℝ}
    {E : B → Finset X} {w : B → ℝ} {H : Finset B}
    (hr : 0 < ρ) (tiny : ρ ≤ 1/2) (pos : 0 < D) (hd : 0 < δ) (small : δ ≤ 1/2)
    (ok : bounded E w H U (j+1) D δ (tolerance j δ ρ)) :
    smallCover U (reduction j δ) (avoids E H) ((records U ρ).card^(j+1)) :=
  at_rank U j hr tiny B E w H D δ pos hd small ok

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

def gain : ℕ → ℝ
  | 0 => 1
  | j+1 => gain j / (8*((j:ℝ)+1))

def coefficient : ℕ → ℝ
  | 0 => 1/2
  | j+1 => coefficient j / (16*(8*((j:ℝ)+1))^(2*j))

lemma gain_pos (j : ℕ) : 0 < gain j := by
  induction j <;> rw [gain] <;> positivity

lemma coefficient_pos (j : ℕ) : 0 < coefficient j := by
  induction j <;> rw [coefficient] <;> positivity

theorem reduction_eq (j : ℕ) (δ : ℝ) : reduction j δ = gain j * δ := by
  induction j generalizing δ with
  | zero => simp [reduction,gain]
  | succ j ih =>
    rw [reduction,ih,gain,next]
    ring

theorem tolerance_eq (j : ℕ) (δ ρ : ℝ) :
    tolerance j δ ρ = coefficient j * δ^(2*j) * ρ^j := by
  induction j generalizing δ with
  | zero => simp [tolerance,coefficient]
  | succ j ih =>
    rw [tolerance,ih,coefficient,next,share,div_pow,Nat.mul_succ,pow_add,pow_succ ρ]
    ring

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {N : Finset X} {T g : ℝ} {K : ℕ} {goal : Finset X → Prop}

def coverAt (U : Finset X) (goal : Finset X → Prop) (b : ℝ) (k : ℕ) :=
  ∃ C : Finset (Finset X), C.card ≤ k ∧
    (∀ V ∈ C, V ⊆ U ∧ (V.card : ℝ) ≤ b) ∧
    ∀ I ⊆ U, goal I → ∃ V ∈ C, I ⊆ V

lemma single {U : Finset X} {b : ℝ} (le : (U.card:ℝ) ≤ b) (hk : 0 < K) :
    coverAt U goal b K :=
  ⟨{U},by simpa using (show 1 ≤ K from hk),by simpa using le,fun I hi _ => ⟨_,mem_singleton_self _,hi⟩⟩

lemma merge {U : Finset X} {b : ℝ} {k : ℕ}
    (first : smallCover U g goal K)
    (more : ∀ V ⊆ U, (V.card:ℝ) ≤ (1-g)*U.card → coverAt V goal b k) :
    coverAt U goal b (K*k) := by
  obtain ⟨C,sz,tiny,all⟩ := first
  choose f count ok good using fun V : ↥C => more V.val (tiny _ V.property).1 (tiny _ V.property).2
  refine ⟨univ.biUnion f,?_,?_,?_⟩
  · apply le_trans (card_biUnion_le_card_mul _ _ k (fun v _ => count v))
    rw [card_univ,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ sz
  · intro W hW
    obtain ⟨V,_,inV⟩ := mem_biUnion.mp hW
    obtain ⟨sub,le⟩ := ok V W inV
    exact ⟨sub.trans (tiny _ V.property).1,le⟩
  intro I sub gi
  obtain ⟨V,hV,inside⟩ := all I sub gi
  obtain ⟨W,hW,cover⟩ := good ⟨V,hV⟩ I inside gi
  exact ⟨W,mem_biUnion.mpr ⟨_,mem_univ _,hW⟩,cover⟩

theorem rounds (step : ∀ U ⊆ N, T < (U.card:ℝ) → smallCover U g goal K)
    (shrink : g ≤ 1) (hk : 0 < K) (r : ℕ) (U : Finset X) (inside : U ⊆ N) :
    coverAt U goal (max T ((1-g)^r*U.card)) (K^r) := by
  induction r generalizing U with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    exact single (le_max_right _ _) Nat.one_pos
  | succ r ih =>
    by_cases small : (U.card:ℝ) ≤ T
    · exact single (small.trans (le_max_left _ _)) (pow_pos hk _)
    rw [pow_succ' K]
    apply merge (step _ inside (lt_of_not_ge small))
    intro V sub sz
    obtain ⟨C,count,cap,all⟩ := ih V (sub.trans inside)
    refine ⟨C,count,fun W hW => ⟨(cap W hW).1,(cap W hW).2.trans ?_⟩,all⟩
    rw [pow_succ,mul_assoc]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left sz (pow_nonneg (sub_nonneg.mpr shrink) _))

lemma record_mono {U : Finset X} (ρ : ℝ) (hr : 0 ≤ ρ) (sub : U ⊆ N) :
    records U ρ ⊆ records N ρ := by
  intro S hS
  obtain ⟨hs,le⟩ := mem_filter.mp hS
  have cmp : (U.card:ℝ) ≤ N.card := by exact_mod_cast card_le_card sub
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hs).trans sub),
    le.trans (mul_le_mul_of_nonneg_left cmp hr)⟩

theorem containers {j r : ℕ} {δ ρ : ℝ}
    (hd : 0 < δ) (small : δ ≤ 1/2) (hr : 0 < ρ) (tiny : ρ ≤ 1/2)
    (step : ∀ U ⊆ N, T < (U.card:ℝ) →
      ∃ (B : Type) (E : B → Finset X) (w : B → ℝ) (H : Finset B) (D : ℝ),
        0 < D ∧ bounded E w H U (j+1) D δ (tolerance j δ ρ) ∧
        ∀ I, goal I → avoids E H I)
    (enough : (1-reduction j δ)^r * N.card ≤ T) :
    coverAt N goal T ((records N ρ).card^((j+1)*r)) := by
  have localStep (U) (sub : U ⊆ N) (big : T < (U.card:ℝ)) :
      smallCover U (reduction j δ) goal ((records N ρ).card^(j+1)) := by
    obtain ⟨B,E,w,H,D,pos,ok,ind⟩ := step U sub big
    exact change_cover (shrink hr tiny pos hd small ok)
      (Nat.pow_le_pow_left (card_le_card (record_mono ρ hr.le sub)) _) ind
  have le := (decrease j hd).2.trans (small.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have final := rounds localStep le (pow_pos (positive hr _) _) r N (Subset.refl _)
  rwa [max_eq_left enough,← pow_mul] at final

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {q : ℕ}

structure grouping (S : Finset X) (q : ℕ) (C : Finset (Finset X)) : Prop where
  inside : ∀ B ∈ C, B ⊆ S
  size : ∀ B ∈ C, B.card = q
  unique : ∀ B ∈ C, ∀ T ∈ C, ∀ x ∈ B, x ∈ T → B = T
  rest : S.card ≤ q*C.card + (q-1)

theorem group (S : Finset X) (hq : 0 < q) : ∃ C, grouping S q C := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card < q
    · exact ⟨∅,⟨by simp,by simp,by simp,by simp; omega⟩⟩
    obtain ⟨B,sub,sz⟩ := exists_subset_card_eq (le_of_not_gt small)
    have left := card_sdiff_of_subset sub
    have less : S \ B ⊂ S := ⟨sdiff_subset,fun h => by have := card_le_card h; omega⟩
    obtain ⟨C,ok⟩ := ih _ less
    have separate (T) (hT : T ∈ C) (x) (hx : x ∈ T) : x ∉ B :=
      (mem_sdiff.mp (ok.inside T hT hx)).2
    have new : B ∉ C := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (sz.symm ▸ hq : 0 < B.card)
      exact separate B h x hx hx
    refine ⟨insert B C,?_,?_,?_,?_⟩
    · intro T ht
      rcases mem_insert.mp ht with rfl|prev
      · exact sub
      exact (ok.inside _ prev).trans sdiff_subset
    · intro T ht
      rcases mem_insert.mp ht with rfl|prev
      · exact sz
      exact ok.size _ prev
    · intro R hr T ht x hx hy
      rcases mem_insert.mp hr with rfl|a <;> rcases mem_insert.mp ht with rfl|b
      · rfl
      · exact (separate _ b _ hy hx).elim
      · exact (separate _ a _ hx hy).elim
      exact ok.unique _ a _ b _ hx hy
    rw [card_insert_of_notMem new,mul_add,mul_one]
    have := ok.rest
    omega

variable (V : Finset Y) (C : Y → Finset (Finset X))

def groups := V.biUnion fun y => (C y).image (fun S => (y,S))

lemma member {p : Y × Finset X} :
    p ∈ groups V C ↔ p.1 ∈ V ∧ p.2 ∈ C p.1 := by
  rcases p with ⟨y,S⟩
  simp [groups]

lemma group_count : (groups V C).card = ∑ y ∈ V, (C y).card := by
  unfold groups
  rw [card_biUnion]
  · apply sum_congr rfl
    intro y _
    exact card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj eq).2)
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨_,_,rfl⟩ := mem_image.mp hp
  obtain ⟨_,_,eq⟩ := mem_image.mp hq
  exact ne (Prod.mk.inj eq).1.symm

def count (S : Finset X) (R : X → Y → Prop) (y : Y) := S.filter fun x => R x y
def seen (V : Finset Y) (R : X → Y → Prop) (x : X) := V.filter (R x)

variable {C : Y → Finset (Finset X)} {S : Finset X} {R : X → Y → Prop}

lemma count_swap : ∑ y ∈ V, (count S R y).card = ∑ x ∈ S, (seen V R x).card := by
  simp only [count,seen,card_filter]
  rw [sum_comm]

lemma long_rows (ok : ∀ y, grouping (count S R y) q (C y)) :
    ∑ x ∈ S, (seen V R x).card ≤ q * (groups V C).card + V.card * (q-1) := by
  have le := sum_le_sum (s:=V) fun y _ => (ok y).rest
  rwa [count_swap,sum_add_distrib,← mul_sum,← group_count,sum_const,nsmul_eq_mul,Nat.cast_id] at le

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {q D M : ℕ} {V : Finset Y} {N S : Finset X}
variable {C : Y → Finset (Finset X)} {R : X → Y → Prop}

def twice (V : Finset Y) (R : X → Y → Prop) (a b : X) :=
  V.filter fun y => R a y ∧ R b y

def shallow (V : Finset Y) (R : X → Y → Prop) (q : ℕ) (I : Finset X) :=
  ∀ y ∈ V, (count I R y).card < q

structure regular (V : Finset Y) (R : X → Y → Prop) (N : Finset X) (D M : ℕ) (η : ℝ) : Prop where
  total : V.card ≤ M*D
  rows : ∀ x ∈ N, (seen V R x).card = D
  overlaps : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ((twice V R a b).card : ℝ) ≤ η * D

variable (ok : ∀ y, grouping (count S R y) q (C y))

include ok in
lemma thin {I : Finset X} (few : shallow V R q I) : avoids Prod.snd (groups V C) I := by
  intro p hp sub
  obtain ⟨hy,h⟩ := (member _ _).mp hp
  have inside : p.2 ⊆ count I R p.1 := by
    intro x hx
    exact mem_filter.mpr ⟨sub hx,(mem_filter.mp ((ok p.1).inside p.2 h hx)).2⟩
  exact (few p.1 hy).not_ge (((ok p.1).size _ h).symm.le.trans (card_le_card inside))

include ok in
lemma one_row {x : X} {P : Finset (Y × Finset X)}
    (source : ∀ a ∈ P, a ∈ groups V C ∧ x ∈ a.2) :
    Set.InjOn (@Prod.fst Y (Finset X)) (P : Set (Y × Finset X)) := by
  rintro ⟨i,A⟩ a ⟨j,B⟩ b eq
  change i = j at eq
  subst j
  obtain ⟨hA,xA⟩ := source _ a
  obtain ⟨hB,xB⟩ := source _ b
  exact Prod.ext rfl ((ok i).unique A ((member _ _).mp hA).2 B ((member _ _).mp hB).2 x xA xB)

variable {η : ℝ} (law : regular V R N D M η) (sub : S ⊆ N)

include ok law sub

lemma singleton_cap (x : X) :
    degree Prod.snd (fun _ => 1) (groups V C) x ≤ D := by
  let A := (groups V C).filter fun a => x ∈ a.2
  have one := one_row (V:=V) (P:=A) (x:=x) ok (fun _ h => mem_filter.mp h)
  have inside (a : Y × Finset X) (ha : a ∈ A) : a.1 ∈ seen V R x ∧ x ∈ N := by
    obtain ⟨inG,hx⟩ := mem_filter.mp ha
    obtain ⟨hv,g⟩ := (member _ _).mp inG
    obtain ⟨hs,h⟩ := mem_filter.mp ((ok a.1).inside _ g hx)
    exact ⟨mem_filter.mpr ⟨hv,h⟩,sub hs⟩
  have le : A.card ≤ D := by
    rcases eq_empty_or_nonempty A with emp|⟨a,ha⟩
    · simp [emp]
    rw [← law.rows x (inside a ha).2]
    exact card_le_card_of_injOn Prod.fst (fun p hp => (inside p hp).1) one
  simp only [degree,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast le

lemma pair_cap (sign : 0 ≤ η) (x z : X) (ne : x ≠ z) :
    joint Prod.snd (fun _ => 1) (groups V C) x z ≤ η * D := by
  let A := (groups V C).filter fun a => x ∈ a.2 ∧ z ∈ a.2
  have one := one_row (V:=V) (P:=A) (x:=x) ok
    (fun _ h => ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
  have inside (a : Y × Finset X) (ha : a ∈ A) : a.1 ∈ twice V R x z ∧ x ∈ N ∧ z ∈ N := by
    obtain ⟨inG,hx,hz⟩ := mem_filter.mp ha
    obtain ⟨hv,g⟩ := (member _ _).mp inG
    obtain ⟨sx,h⟩ := mem_filter.mp ((ok a.1).inside _ g hx)
    obtain ⟨sz,h'⟩ := mem_filter.mp ((ok a.1).inside _ g hz)
    exact ⟨mem_filter.mpr ⟨hv,h,h'⟩,sub sx,sub sz⟩
  simp only [joint,sum_const,nsmul_eq_mul,mul_one]
  change (A.card:ℝ) ≤ _
  rcases eq_empty_or_nonempty A with emp|⟨a,ha⟩
  · rw [emp,card_empty,Nat.cast_zero]; positivity
  obtain ⟨_,xn,zn⟩ := inside a ha
  apply le_trans _ (law.overlaps x xn z zn ne)
  have le : A.card ≤ (twice V R x z).card :=
    card_le_card_of_injOn Prod.fst (fun p hp => (inside p hp).1) one
  exact_mod_cast le

lemma many_groups (big : 2*q*M ≤ S.card) :
    S.card*D ≤ 2*q*(groups V C).card := by
  have eq : ∑ x ∈ S, (seen V R x).card = S.card*D := by
    rw [sum_congr rfl (fun x hx => law.rows _ (sub hx)),sum_const,nsmul_eq_mul,Nat.cast_id]
  have le := long_rows V ok
  rw [eq] at le
  have cmp := Nat.mul_le_mul law.total (Nat.sub_le q 1)
  have room := Nat.mul_le_mul_right D big
  nlinarith

theorem density (sign : 0 ≤ η) (hq : 0 < q) (big : 2*q*M ≤ S.card) :
    bounded Prod.snd (fun _ => 1) (groups V C) S q D (1/(2*q)) η := by
  have high := many_groups ok law sub big
  refine ⟨⟨?_,?_⟩,fun _ _ => zero_le_one,?_,singleton_cap ok law sub,pair_cap ok law sub sign⟩
  · intro p h
    exact ((ok p.1).inside _ ((member _ _).mp h).2).trans (filter_subset _ _)
  · intro p h
    exact (ok p.1).size _ ((member _ _).mp h).2
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have hn : (0:ℝ) < q := by exact_mod_cast hq
  field_simp
  nlinarith [show (S.card:ℝ)*D ≤ 2*q*(groups V C).card by exact_mod_cast high]

end
end ThinContainers
end

section
namespace ThinContainers
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {j D M r : ℕ} {ρ : ℝ} {V : Finset Y} {N : Finset X}
variable {R : X → Y → Prop}

def level (j : ℕ) : ℝ := 1/(2*((j:ℝ)+1))

lemma valid (j : ℕ) : 0 < level j ∧ level j ≤ 1/2 := by
  unfold level
  constructor
  · positivity
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by
    have hj : (0:ℝ) ≤ j := by positivity
    linarith)

theorem regions (hr : 0 < ρ) (tiny : ρ ≤ 1/2) (pos : 0 < D)
    (law : regular V R N D M (tolerance j (level j) ρ))
    (enough : (1-reduction j (level j))^r * N.card ≤ ((2*(j+1)*M:ℕ) : ℝ)) :
    coverAt N (shallow V R (j+1)) ((2*(j+1)*M:ℕ):ℝ) ((records N ρ).card^((j+1)*r)) := by
  obtain ⟨hd,small⟩ := valid j
  apply containers hd small hr tiny _ enough
  intro S sub le
  have big : 2*(j+1)*M ≤ S.card := by exact_mod_cast le.le
  choose C ok using fun y => group (count S R y) (Nat.succ_pos j)
  refine ⟨Y × Finset X,Prod.snd,fun _ => 1,groups V C,D,by positivity,?_,fun _ => thin ok⟩
  have sign := (tolerance_le j hd small hr tiny).1.le
  simpa only [Nat.cast_succ,level] using density ok law sub sign (Nat.succ_pos j) big

theorem integer_cover (hr : 0 < ρ) (tiny : ρ ≤ 1/2) (pos : 0 < D)
    (law : regular V R N D M (tolerance j (level j) ρ))
    (enough : (1-reduction j (level j))^r * N.card ≤ ((2*(j+1)*M:ℕ) : ℝ)) :
    ∃ C : Finset (Finset X), C.card ≤ (records N ρ).card^((j+1)*r) ∧
      (∀ U ∈ C, U ⊆ N ∧ U.card ≤ 2*(j+1)*M) ∧
      ∀ I ⊆ N, shallow V R (j+1) I → ∃ U ∈ C, I ⊆ U := by
  obtain ⟨C,how,bounds,ok⟩ := regions hr tiny pos law enough
  refine ⟨C,how,fun U hU => ⟨(bounds _ hU).1,?_⟩,ok⟩
  exact_mod_cast (bounds _ hU).2

end
end ThinContainers
end

section
namespace PairWitness
open Finset
noncomputable section
variable {l c r : ℕ} {X U : Type*}

abbrev Grid (l : ℕ) := Fin l × Fin (2*l^4)
abbrev Line (l : ℕ) := Fin (l^3) × Fin (l^4)

lemma card_grid (l : ℕ) : Fintype.card (Grid l) = 2*l^5 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  ring

lemma card_line (l : ℕ) : Fintype.card (Line l) = l^7 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_add]

def atLine (a : Line l) (i : Fin l) : Grid l :=
  (i,⟨a.1.val*i.val+a.2.val,by
    have b : a.1.val*i.val ≤ l^4 :=
      (Nat.mul_le_mul a.1.isLt.le i.isLt.le).trans (by rw [← pow_succ])
    have t := a.2.isLt
    omega⟩)

lemma determine (a b : Line l) {i j : Fin l} (ne : i ≠ j)
    (p : atLine a i = atLine b i) (q : atLine a j = atLine b j) : a = b := by
  have hp : a.1.val*i.val+a.2.val = b.1.val*i.val+b.2.val :=
    congrArg (fun u => u.2.val) p
  have hq : a.1.val*j.val+a.2.val = b.1.val*j.val+b.2.val :=
    congrArg (fun u => u.2.val) q
  have ha : a.1.val = b.1.val := by
    have e : i.val ≠ j.val := fun x => ne (Fin.ext x)
    rcases lt_or_gt_of_ne e with lt|gt
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
      apply Nat.mul_right_cancel (show 0 < d by omega)
      rw [hd,mul_add,mul_add] at hq
      omega
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le gt.le
      apply Nat.mul_right_cancel (show 0 < d by omega)
      rw [hd,mul_add,mul_add] at hp
      omega
  rw [ha] at hp
  exact Prod.ext (Fin.ext ha) (Fin.ext (Nat.add_left_cancel hp))

def through (p q : Grid l) (a : Line l) : Prop :=
  p.1 ≠ q.1 ∧ atLine a p.1 = p ∧ atLine a q.1 = q

def lookup (V : Finset X) (e : ↥V ↪ Line l × Fin c) (p q : Grid l) : Finset X := by
  classical
  exact (univ.filter fun x : ↥V => through p q (e x).1).image Subtype.val

lemma lookup_spec (V : Finset X) (e : ↥V ↪ Line l × Fin c) (x : ↥V) (p q : Grid l)
    (h : through p q (e x).1) : x.val ∈ lookup V e p q := by
  classical
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma lookup_bound (V : Finset X) (e : ↥V ↪ Line l × Fin c) (p q : Grid l) :
    (lookup V e p q).card ≤ c := by
  classical
  unfold lookup
  apply card_image_le.trans
  apply le_trans _ (card_fin c).le
  apply card_le_card_of_injOn (fun x : ↥V => (e x).2) (fun _ _ => mem_univ _)
  intro x hx y hy eq
  obtain ⟨ne,px,qx⟩ := (mem_filter.mp hx).2
  obtain ⟨_,py,qy⟩ := (mem_filter.mp hy).2
  exact e.injective (Prod.ext (determine _ _ ne (px.trans py.symm) (qx.trans qy.symm)) eq)

lemma lookup_same (V : Finset X) (e : ↥V ↪ Line l × Fin c) (p : Grid l) :
    lookup V e p p = ∅ := by
  classical
  simp [lookup,through]

theorem lookup_all (V : Finset X) (e : ↥V ↪ Line l × Fin c)
    (prev : U → Fin r) (f : U → Grid l) (allowed : U → Prop)
    (short : r < l) (full : ∀ w : Grid l, ∃ u, allowed u ∧ f u = w) :
    ∀ x ∈ V, ∃ u v, allowed u ∧ allowed v ∧ prev u = prev v ∧
      x ∈ lookup V e (f u) (f v) := by
  intro x hx
  let a := (e ⟨x,hx⟩).1
  choose u ok eq using fun i => full (atLine a i)
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => prev (u i))
    (by simpa only [Fintype.card_fin] using short)
  refine ⟨u i,u j,ok i,ok j,same,?_⟩
  rw [eq i,eq j]
  exact lookup_spec V e ⟨x,hx⟩ _ _ ⟨ne,rfl,rfl⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
noncomputable section
variable {r c k s : ℕ} {X U : Type*}

def Recovers {l : ℕ} (prev : U → Fin r) (table : U → U → Finset X)
    (f : U → Grid l) (V : Finset X) : Prop :=
  ∀ A : U → Prop, (∀ w, ∃ u, A u ∧ f u = w) →
    ∀ x ∈ V, ∃ u v, A u ∧ A v ∧ prev u = prev v ∧ x ∈ table u v

lemma byRoute (l : ℕ → ℕ) (f : ∀ j, U → Grid (l j)) (V : ℕ → Finset X)
    (width : ∀ j, (V j).card ≤ (l j)^7*c)
    (rapid : ∀ j, l j * (2*(l j)^5) ≤ l (j+s))
    (steps j : ℕ) (prev : U → Fin r) (short : r < l j) :
    ∃ table : U → U → Finset X, (∀ u v, (table u v).card ≤ c) ∧
      ∀ i < steps, Recovers prev table (f (j+s*i)) (V (j+s*i)) := by
  classical
  induction steps generalizing j r with
  | zero => exact ⟨fun _ _ => ∅,fun _ _ => by simp,fun _ h => by omega⟩
  | succ steps ih =>
    let H := Fin r × Grid (l j)
    let enc := Fintype.equivFin H
    let push : U → Fin (Fintype.card H) := fun u => enc (prev u,f j u)
    have short' : Fintype.card H < l (j+s) := by
      rw [Fintype.card_prod,Fintype.card_fin,card_grid]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right short
        (Nat.mul_pos (by decide) (Nat.pow_pos (show 0 < l j by omega)))) (rapid j)
    obtain ⟨T,bd,all⟩ := ih (j+s) push short'
    have room : Fintype.card ↥(V j) ≤ Fintype.card (Line (l j) × Fin c) := by
      rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,card_line]
      exact width j
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
    let L (u v : U) := if f j u = f j v then T u v else lookup (V j) e (f j u) (f j v)
    refine ⟨L,fun u v => ?_,?_⟩
    · unfold L
      split
      · exact bd u v
      · exact lookup_bound _ _ _ _
    intro i hi
    cases i with
    | zero =>
      rw [mul_zero,add_zero]
      intro A ha x hx
      obtain ⟨u,v,hu,hv,eq,h⟩ := lookup_all _ e prev (f j) A short ha x hx
      refine ⟨u,v,hu,hv,eq,?_⟩
      unfold L
      split
      · rename_i same
        rw [same,lookup_same] at h
        exact False.elim (notMem_empty _ h)
      · exact h
    | succ i =>
      rw [show j+s*(i+1)=j+s+s*i by ring]
      intro A ha x hx
      obtain ⟨u,v,hu,hv,eq,h⟩ := all i (by omega) A ha x hx
      have both : (prev u,f j u) = (prev v,f j v) := enc.injective eq
      refine ⟨u,v,hu,hv,congrArg Prod.fst both,?_⟩
      simpa only [L,ite_eq_left (show f j u = f j v from congrArg Prod.snd both)] using h

theorem assemble (l : ℕ → ℕ) (f : ∀ j, (X × Fin k) → Grid (l j)) (V : ℕ → Finset X)
    (width : ∀ j, (V j).card ≤ (l j)^7*c) (large : ∀ j, 1 < l j)
    (routes : 0 < s) (rapid : ∀ j, l j * (2*(l j)^5) ≤ l (j+s)) (stop : ℕ) :
    ∃ L : X → X → Finset X, (∀ x y, (L x y).card ≤ s*(k*k)*c) ∧
      ∀ j < stop, ∀ B : Finset X, (∀ w, ∃ p, p.1 ∈ B ∧ f j p = w) →
        ∀ z ∈ V j, ∃ x ∈ B, ∃ y ∈ B, z ∈ L x y := by
  classical
  choose tab small use using fun a : Fin s =>
    byRoute l f V width rapid stop a.val (fun _ => (0 : Fin 1)) (large a.val)
  let I := Fin s × Fin k × Fin k
  let cell (x y : X) (a : I) := tab a.1 (x,a.2.1) (y,a.2.2)
  refine ⟨fun x y => univ.biUnion (cell x y),fun x y => ?_,?_⟩
  · apply (card_biUnion_le_card_mul _ _ c (fun a _ => small a.1 _ _)).trans
    simp [I]
  intro j hj B full z hz
  let a : Fin s := ⟨j % s,Nat.mod_lt _ routes⟩
  have h := use a (j/s) (lt_of_le_of_lt (Nat.div_le_self _ _) hj)
  have eq : a.val+s*(j/s)=j := Nat.mod_add_div _ _
  rw [eq] at h
  obtain ⟨p,q,hp,hq,_,hit⟩ := h (fun u => u.1 ∈ B) full z hz
  exact ⟨p.1,hp,q.1,hq,mem_biUnion.mpr ⟨(a,p.2,q.2),mem_univ _,hit⟩⟩

end
end PairWitness
end

section
namespace SignaturePool
open Finset

lemma ratio_lower {w n k : ℕ} (hw : 1 ≤ w) (le : w*k ≤ n) : w^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at le
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (w^k)]
      exact Nat.mul_le_mul (by rw [Nat.mul_succ]; exact le) (ih (by omega))

private lemma gap (x m : ℕ) :
    (x+1)^(m+1) ≤ (x+1)*x^m+m*(x+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = x*(x+1)^(m+1)+(x+1)^(m+1) := by rw [pow_succ _ (m+1)]; ring
      _ ≤ x*((x+1)*x^m+m*(x+1)^m)+(x+1)^(m+1) := by gcongr
      _ = (x+1)*x^(m+1)+(m+1)*(x+1)^(m+1)-m*(x+1)^m := by
        apply Eq.symm
        apply Nat.sub_eq_of_eq_add
        ring
      _ ≤ _ := Nat.sub_le _ _

lemma factor_two (d : ℕ) : (2*d+1)^d ≤ 2*(2*d)^d := by
  have l := gap (2*d) d
  rw [pow_succ] at l
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  change (d+1)*_ ≤ (d+1)*_
  nlinarith only [l,Nat.zero_le ((2*d)^d)]

lemma ratio_upper {d n r : ℕ} (hd : 0 < d) (le : n ≤ d*r) :
    n.choose r ≤ (4*d)^r := by
  refine (Nat.choose_le_choose r le).trans ?_
  have lo : r ≤ d*r := by nlinarith
  have term : (2*d)^(d*r-r)*(d*r).choose r ≤ (1+2*d)^(d*r) := by
    rw [add_pow]
    have h := single_le_sum (s := range (d*r+1))
      (f := fun m => (1:ℕ)^m*(2*d)^(d*r-m)*↑((d*r).choose m))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le lo))
    simpa only [one_pow,one_mul,Nat.cast_id] using h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d*r-r) (show 0 < 2*d by omega))
  apply term.trans
  rw [add_comm 1,pow_mul]
  apply (Nat.pow_le_pow_left (factor_two d) r).trans
  rw [mul_pow,← pow_mul,show 4*d = 2*(2*d) by ring,mul_pow 2 (2*d) r,
    ← mul_assoc, mul_comm ((2*d)^(d*r-r)) (2^r),mul_assoc,
    ← pow_add,Nat.sub_add_cancel lo]

end SignaturePool
end

section
namespace PairWitness

def height : ℕ → ℕ
  | 0 => 1
  | j+1 => height j + (height j+15)/16

def side (j : ℕ) := 2^height j
def trials (l : ℕ) := 2*l^6
def blocks (D h : ℕ) := 256*D*(h+1)
def budget (D j : ℕ) := 32 * trials (side j) * blocks D (height j)
def cells (D : ℕ) := 2^22*D

lemma height_ge (j : ℕ) : j+1 ≤ height j := by
  induction j with
  | zero => simp [height]
  | succ j ih => rw [height]; omega

lemma side_gt (j : ℕ) : 1 < side j :=
  Nat.one_lt_two_pow (by have := height_ge j; omega)

lemma trials_pos (j : ℕ) : 0 < trials (side j) :=
  Nat.mul_pos (by decide) (Nat.pow_pos (lt_trans (by decide) (side_gt j)))

lemma height_step (i j : ℕ) :
    16*height j+i*height j ≤ 16*height (j+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul i,Nat.add_succ j i]
    change _ ≤ 16*(height (j+i)+(height (j+i)+15)/16)
    omega

lemma side_rapid (j : ℕ) : side j * (2*side j^5) ≤ side (j+64) := by
  have u (i : ℕ) : 2*height i ≤ height (i+16) := by
    have := height_step 16 i
    omega
  unfold side
  rw [← pow_mul,← mul_assoc,← pow_succ,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a := u j
  have b := u (j+16)
  have c := u (j+32)
  have d := u (j+48)
  change 2*height (j+16) ≤ height (j+32) at b
  change 2*height (j+32) ≤ height (j+48) at c
  change 2*height (j+48) ≤ height (j+64) at d
  have := height_ge j
  omega

lemma budget_zero (D : ℕ) : budget D 0 ≤ cells D := by
  simp only [budget,blocks,trials,side,height,cells]
  omega

private lemma pay_log (h : ℕ) : h+(h+15)/16+1 ≤ 2^(h/2+2) := by
  rw [pow_add]
  have := Nat.lt_two_pow_self (n:=h/2)
  omega

lemma budget_next (D j : ℕ) : budget D (j+1) ≤ (side j)^7*cells D := by
  let h := height j
  have grow : height (j+1)=h+(h+15)/16 := rfl
  calc
    _ = 2^14*D*((2^height (j+1))^6)*(height (j+1)+1) := by
      unfold budget blocks trials side
      ring
    _ ≤ 2^14*D*((2^height (j+1))^6)*2^(h/2+2) :=
      Nat.mul_le_mul_left _ (by rw [grow]; exact pay_log h)
    _ = 2^(14+height (j+1)*6+(h/2+2))*D := by rw [pow_add 2 (14+height (j+1)*6),pow_add _ 14,pow_mul]; ring
    _ ≤ 2^(h*7+22)*D := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      omega
    _ = _ := by rw [pow_add,pow_mul]; unfold cells side h; ring

lemma traces_small (D h : ℕ) (hd : 0 < D) :
    let l := 2^h
    let m := 32*trials l*blocks D h
    2*(2*m+D).choose D < 2^(blocks D h/4) := by
  dsimp only
  let a := 2^16*(2^h)^6*(h+1)
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos
    (Nat.pow_pos (by decide)))) (Nat.succ_pos _)
  have big : 2*(32*trials (2^h)*blocks D h)+D ≤ a*D := by
    unfold trials blocks a
    have z : 1 ≤ (2^h)^6*(h+1) := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
      (Nat.succ_pos _)
    nlinarith only [Nat.mul_le_mul_right D z]
  have base : 4*a ≤ 2^(18+7*h) := by
    calc
      _ = 2^18*(2^h)^6*(h+1) := by unfold a; ring
      _ ≤ 2^18*(2^h)^6*2^h := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=h))
      _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((SignaturePool.ratio_upper ha big).trans
    (Nat.pow_le_pow_left base D)))
  rw [← pow_mul, mul_comm,← pow_succ]
  apply Nat.pow_lt_pow_right (by decide)
  unfold blocks
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  nlinarith only [hd,Nat.zero_le (h*D)]

lemma dual_small (e l : ℕ) (hl : 1 < l) :
    2*(trials l+1)^e < l^(8*(e+1)) := by
  have p : 4 ≤ l^2 := Nat.pow_le_pow_left (show 2 ≤ l from hl) 2
  have q : 1 ≤ l^6 := Nat.pow_pos (show 0 < l by omega)
  have z : trials l+1 ≤ l^8 := by
    rw [show 8=6+2 by rfl,pow_add]
    unfold trials
    nlinarith only [q,Nat.mul_le_mul_left (l^6) p]
  rw [pow_mul,pow_succ,mul_comm (2:ℕ)]
  apply Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left z _)
  · exact lt_of_lt_of_le (show 2 < 2^8 by decide) (Nat.pow_le_pow_left hl _)
  · exact Nat.pow_pos (Nat.pow_pos (show 0 < l by omega))

end PairWitness
end

section
namespace PairWitness
open Finset
noncomputable section
variable {X I : Type*} {D k : ℕ}

def Meets (V E : Finset X) : Prop := ∃ x ∈ V, x ∈ E

def Renders (E : I → Finset X) (j k : ℕ) : Prop :=
  ∃ f : X × Fin k → Grid (side j), ∀ B : Finset X, (∀ i, Meets B (E i)) →
    ∀ w, ∃ p, p.1 ∈ B ∧ f p = w

def Split (E : I → Finset X) (D k j : ℕ) : Prop :=
  (∃ V : Finset X, V.card ≤ budget D j ∧ ∀ i, Meets V (E i)) ∨ Renders E j k

def fires (R : Finset X) (L : X → X → Finset X) (B : Finset X) : Finset X := by
  classical
  exact R ∪ B.biUnion fun x => B.biUnion (L x)

lemma header {x : X} {R : Finset X} (L : X → X → Finset X) (B : Finset X) (hx : x ∈ R) :
    x ∈ fires R L B := by
  classical
  exact mem_union_left _ hx

lemma emit {z : X} (R : Finset X) {L : X → X → Finset X} {B : Finset X}
    (out : ∃ x ∈ B, ∃ y ∈ B, z ∈ L x y) : z ∈ fires R L B := by
  classical
  obtain ⟨x,hx,y,hy,h⟩ := out
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨y,hy,h⟩⟩)

lemma fires_bound {c a : ℕ} {R : Finset X} {L : X → X → Finset X}
    (small : R.card ≤ a) (size : ∀ x y, (L x y).card ≤ c) (B : Finset X) :
    (fires R L B).card ≤ a + B.card*(B.card*c) := by
  classical
  apply (card_union_le _ _).trans
  exact Nat.add_le_add small (card_biUnion_le_card_mul _ _ _ fun x _ =>
    card_biUnion_le_card_mul _ _ _ fun y _ => size x y)

variable [LinearOrder I] (E : I → Finset X)

def Early (D j : ℕ) (i : I) : Prop :=
  ∃ V : Finset X, V.card ≤ budget D j ∧ ∀ a < i, Meets V (E a)

def Before (B : Finset X) (i : I) : Prop := ∀ a < i, Meets B (E a)

def Detects (R : Finset X) (L : X → X → Finset X) : Prop :=
  ∀ B i, Before E B i → Meets (fires R L B) (E i)

variable [Fintype I]

private lemma header_exists (inh : ∀ i, (E i).Nonempty) (D j : ℕ) :
    ∃ V : Finset X, V.card ≤ budget D j + 1 ∧ ∀ i, Early E D j i → Meets V (E i) := by
  classical
  let A := univ.filter (Early E D j)
  by_cases h : A.Nonempty
  · let t := A.max' h
    obtain ⟨U,bd,good⟩ := (mem_filter.mp (A.max'_mem h)).2
    obtain ⟨x,hx⟩ := inh t
    refine ⟨insert x U,(card_insert_le _ _).trans (Nat.add_le_add_right bd 1),?_⟩
    intro i hi
    have le : i ≤ t := le_max' A i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rcases lt_or_eq_of_le le with lt|rfl
    · obtain ⟨y,hy,p⟩ := good i lt
      exact ⟨y,mem_insert_of_mem hy,p⟩
    · exact ⟨x,mem_insert_self _ _,hx⟩
  · exact ⟨∅,by simp,fun i hi => (h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩

private lemma trigger (j : ℕ)
    (dich : ∀ A : Finset I, Split (fun i : ↥A => E i) D k j) :
    ∃ f : X × Fin k → Grid (side j), ∀ B i, Before E B i → ¬Early E D j i →
      ∀ w, ∃ p, p.1 ∈ B ∧ f p = w := by
  classical
  let P := univ.filter fun i => ¬Early E D j i
  by_cases h : P.Nonempty
  · let a := P.min' h
    let A := univ.filter fun i => i < a
    rcases dich A with ⟨V,bd,good⟩|⟨f,ok⟩
    · have bad : ¬Early E D j a := (mem_filter.mp (P.min'_mem h)).2
      exact (bad ⟨V,bd,fun i hi => good ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩⟩).elim
    · refine ⟨f,?_⟩
      intro B i before late
      have le : a ≤ i := min'_le P i (mem_filter.mpr ⟨mem_univ _,late⟩)
      exact ok B fun p => before p.val (lt_of_lt_of_le (mem_filter.mp p.property).2 le)
  · have pos : 0 < side j := lt_trans (by decide) (side_gt j)
    let w : Grid (side j) := (⟨0,pos⟩,⟨0,Nat.mul_pos (by decide) (Nat.pow_pos pos)⟩)
    exact ⟨fun _ => w,fun _ i _ late => (h ⟨i,mem_filter.mpr ⟨mem_univ _,late⟩⟩).elim⟩

lemma last_budget (D j : ℕ) (hd : 0 < D) : j ≤ budget D j := by
  have z := height_ge j
  have w : j ≤ height j+1 := by omega
  apply w.trans
  unfold budget blocks
  rw [← mul_assoc]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) (trials_pos j))
    (Nat.mul_pos (by decide) hd))

theorem via_splits [Fintype X] (hd : 0 < D) (inh : ∀ i, (E i).Nonempty)
    (dich : ∀ j (A : Finset I), Split (fun i : ↥A => E i) D k j) :
    ∃ (R : Finset X) (L : X → X → Finset X), (R.card ≤ cells D + 1) ∧
      (∀ x y, (L x y).card ≤ 64*(k*k)*(cells D+1)) ∧ Detects E R L := by
  classical
  choose V small meets using header_exists E inh D
  choose f ready using fun j => trigger E j (dich j)
  have room (j : ℕ) : (V (j+1)).card ≤ side j^7*(cells D+1) := by
    rw [Nat.mul_succ]
    exact (small _).trans (Nat.add_le_add (budget_next D j)
      (Nat.pow_pos (lt_trans (by decide) (side_gt j))))
  let N := Fintype.card X
  obtain ⟨L,size,use⟩ := assemble side f (fun j => V (j+1)) room side_gt (by decide)
    side_rapid N
  refine ⟨V 0,L,(small 0).trans (Nat.add_le_add_right (budget_zero D) _),size,?_⟩
  intro B i before
  have finish (j : ℕ) (bound : j ≤ N) (early : Early E D j i) :
      Meets (fires (V 0) L B) (E i) := by
    induction j with
    | zero =>
      obtain ⟨x,hx,ex⟩ := meets 0 i early
      exact ⟨x,header L B hx,ex⟩
    | succ j ih =>
      by_cases h : Early E D j i
      · exact ih (by omega) h
      obtain ⟨x,hx,ex⟩ := meets (j+1) i early
      exact ⟨x,emit _ (use j bound B (ready j B i before h) x hx),ex⟩
  apply finish N le_rfl
  refine ⟨univ,by rw [card_univ]; exact last_budget _ _ hd,?_⟩
  intro a _
  obtain ⟨x,hx⟩ := inh a
  exact ⟨x,mem_univ _,hx⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X I Y J : Type*} {d e : ℕ}

def marks [Fintype Y] (p : Y → Prop) : Finset Y := by
  classical
  exact univ.filter p

@[simp] lemma mem_marks [Fintype Y] {p : Y → Prop} {y : Y} : y ∈ marks p ↔ p y := by
  classical
  simp [marks]

def traces [Fintype I] [Fintype Y] (R : I → X → Prop) (g : Y → X) : Finset (Finset Y) := by
  classical
  exact univ.image (fun i => marks fun y => R i (g y))

lemma mem_traces [Fintype I] [Fintype Y] {R : I → X → Prop} {g : Y → X} {S : Finset Y} :
    S ∈ traces R g ↔ ∃ i, (marks fun y => R i (g y)) = S := by
  classical
  simp [traces]

def dim [Fintype I] [Fintype X] (R : I → X → Prop) : ℕ := by
  classical
  exact (traces R id).vcDim

theorem dim_pull [Fintype I] [Fintype X] [Fintype J] [Fintype Y]
    (R : I → X → Prop) (f : J → I) (g : Y → X) :
    dim (fun j y => R (f j) (g y)) ≤ dim R := by
  classical
  unfold dim vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  have sh := mem_shatterer.mp hs
  have inj : Set.InjOn g ↑S := by
    intro x hx y hy eq
    obtain ⟨A,ha,inside⟩ := sh.exists_inter_eq_singleton hx
    obtain ⟨j,rfl⟩ := mem_traces.mp ha
    simp only [id_eq] at inside
    have hxy : x ∈ S ∩ (marks fun z => R (f j) (g z)) := by rw [inside]; simp
    have rx : R (f j) (g x) := (mem_marks (p:=fun z => R (f j) (g z))).mp (mem_inter.mp hxy).2
    rw [eq] at rx
    have hyx : y ∈ S ∩ (marks fun z => R (f j) (g z)) := mem_inter.mpr ⟨hy,mem_marks.mpr rx⟩
    rw [inside] at hyx
    exact (mem_singleton.mp hyx).symm
  have orig : (traces R id).Shatters (S.image g) := by
    intro A ha
    obtain ⟨B,hb,cut⟩ := sh (filter_subset (fun y => g y ∈ A) S)
    obtain ⟨j,rfl⟩ := mem_traces.mp hb
    refine ⟨marks (R (f j)),mem_traces.mpr ⟨f j,rfl⟩,?_⟩
    have iff (y : Y) (hy : y ∈ S) : R (f j) (g y) ↔ g y ∈ A := by
      have h := congrArg (fun t => y ∈ t) cut
      simpa only [mem_inter,mem_filter,mem_marks,hy,true_and,id_eq,eq_iff_iff] using h
    ext x
    rw [mem_inter,mem_marks]
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (iff y hy).mp h
    · intro hx
      refine ⟨ha hx,?_⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (ha hx)
      exact (iff y hy).mpr hx
  rw [← card_image_of_injOn inj]
  exact orig.card_le_vcDim

theorem asSlots (S : Finset X) (hs : S.card ≤ e) :
    ∃ f : Fin e → Option X, ∀ x, x ∈ S ↔ ∃ b, f b = some x := by
  classical
  obtain ⟨inj⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin e) by simpa using hs)
  refine ⟨fun b => (Function.partialInv inj b).map Subtype.val,?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨inj ⟨x,hx⟩,?_⟩
    simp only [Function.partialInv_left inj.injective, Option.map_some]
  · rintro ⟨b,hb⟩
    cases h : Function.partialInv inj b with
    | none => simp [h] at hb
    | some y =>
      have eq : y.val = x := by simpa [h] using hb
      exact eq ▸ y.property

lemma count_slots [Fintype X] (A : Finset (Finset X)) (he : ∀ S ∈ A, S.card ≤ e) :
    A.card ≤ (Fintype.card X + 1)^e := by
  classical
  choose f hf using fun S : ↥A => asSlots S.val (he _ S.property)
  have inj : Function.Injective f := by
    intro S T eq
    apply Subtype.ext
    ext x
    rw [hf S x,hf T x,eq]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

lemma count_padded [Fintype X] (A : Finset (Finset X)) (hd : ∀ S ∈ A, S.card ≤ d) :
    A.card ≤ (Fintype.card X + d).choose d := by
  classical
  let f (S : ↥A) : {s : Finset (X ⊕ Fin d) // s.card = d} :=
    let b := Fin.castLEEmb (show d-S.val.card ≤ d from Nat.sub_le _ _)
    ⟨S.val.disjSum (univ.map b),by
      rw [card_disjSum,card_map,card_fin,Nat.add_sub_of_le (hd _ S.property)]⟩
  have inj : Function.Injective f := by
    intro S T eq
    exact Subtype.ext (disjSum_inj.mp (congrArg Subtype.val eq)).1
  simpa only [Fintype.card_coe,Fintype.card_finset_len,Fintype.card_sum,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

variable [Fintype I] [Fintype X] [Fintype Y] (R : I → X → Prop) (g : Y → X)

lemma shatter_size (S : Finset Y) (hs : S ∈ (traces R g).shatterer) :
    S.card ≤ dim R := by
  classical
  exact (mem_shatterer.mp hs).card_le_vcDim.trans (dim_pull R id g)

lemma padded_bound (hd : dim R ≤ d) :
    (traces R g).card ≤ (Fintype.card Y+d).choose d := by
  classical
  exact (card_le_card_shatterer _).trans (count_padded _ fun S hs =>
    (shatter_size R g S hs).trans hd)

lemma slots_bound (he : dim R ≤ e) :
    (traces R g).card ≤ (Fintype.card Y+1)^e := by
  classical
  exact (card_le_card_shatterer _).trans (count_slots _ fun S hs =>
    (shatter_size R g S hs).trans he)

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def qty (P : A → Prop) : ℕ := (marks P).card

lemma qty_sum (P : A → Prop) : qty P = ∑ x, if P x then 1 else 0 := by
  unfold qty marks
  rw [card_filter]

lemma qty_congr {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) : qty P = qty Q := by
  rw [show P = Q by funext a; exact propext (h a)]

lemma qty_mono {P Q : A → Prop} (h : ∀ a, P a → Q a) : qty P ≤ qty Q := by
  apply card_le_card
  intro a ha
  exact mem_marks.mpr (h a (mem_marks.mp ha))

lemma qty_le (P : A → Prop) : qty P ≤ Fintype.card A := card_le_univ _

lemma qty_not (P : A → Prop) : qty P + qty (fun a => ¬P a) = Fintype.card A := by
  rw [qty_sum,qty_sum,← sum_add_distrib]
  trans ∑ _ : A, (1:ℕ)
  · apply sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h]
  · simp

lemma qty_equiv (e : A ≃ B) (P : B → Prop) : qty (fun a => P (e a)) = qty P := by
  rw [qty_sum,qty_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma qty_curry (P : A → B → Prop) : qty (fun t : A × B => P t.1 t.2) = ∑ a, qty (P a) := by
  simp only [qty_sum,Fintype.sum_prod_type]

lemma qty_swap (P : A → B → Prop) : ∑ a, qty (P a) = ∑ b, qty (fun a => P a b) := by
  simp only [qty_sum]
  exact sum_comm

omit [Fintype B] in
lemma qty_union {P : A → Prop} {T : Finset B} (Q : B → A → Prop)
    (h : ∀ a, P a → ∃ b ∈ T, Q b a) {n : ℕ} (bd : ∀ b ∈ T, qty (Q b) ≤ n) :
    qty P ≤ T.card*n := by
  apply le_trans _ (card_biUnion_le_card_mul T (fun b => marks (Q b)) n bd)
  apply card_le_card
  intro a ha
  obtain ⟨b,hb,ok⟩ := h a (mem_marks.mp ha)
  exact mem_biUnion.mpr ⟨b,hb,mem_marks.mpr ok⟩

lemma qty_small_coord [DecidableEq B] (P : A → Prop) (b : B) :
    Fintype.card A * qty (fun f : B → A => P (f b)) =
      qty P * Fintype.card (B → A) := by
  let perm : A × (B → A) → A × (B → A) :=
    fun q => (q.2 b,Function.update q.2 b q.1)
  have inv : Function.Involutive perm := by
    intro t
    simp [perm]
  have eq := qty_equiv (inv.toPerm perm) (fun t => P t.1)
  change qty (fun t : A × (B → A) => P (t.2 b)) = qty (fun t : A × (B → A) => P t.1) at eq
  rw [qty_curry (fun _ : A => fun f : B → A => P (f b)),
    qty_curry (fun a : A => fun _ : B → A => P a)] at eq
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at eq
  rw [eq,qty_swap (fun a : A => fun _ : B → A => P a),sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]

lemma qty_pins [DecidableEq A] {W : Finset (A × B)} {k : ℕ} (big : k ≤ W.card) [Nonempty B] :
    Fintype.card B^k * qty (fun f : A → B => ∀ p ∈ W, f p.1 = p.2) ≤ Fintype.card (A → B) := by
  let ok := marks (fun f : A → B => ∀ p ∈ W, f p.1 = p.2)
  by_cases h : ok.Nonempty
  · obtain ⟨f,hf⟩ := h
    have pin := mem_marks.mp hf
    let R := W.image Prod.fst
    have same : R.card = W.card := by
      apply card_image_of_injOn
      intro x hx y hy eq
      exact Prod.ext eq ((pin x hx).symm.trans ((congrArg f eq).trans (pin y hy)))
    let g : ↥ok → ({a : A // a ∉ R} → B) := fun t a => t.val a.val
    have inj : Function.Injective g := by
      intro u v eq
      apply Subtype.ext
      funext a
      by_cases ha : a ∈ R
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
        exact ((mem_marks.mp u.property) p hp).trans ((mem_marks.mp v.property) p hp).symm
      · exact congrFun eq ⟨a,ha⟩
    have u := Fintype.card_le_of_injective g inj
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_subtype_compl (fun a => a ∈ R),
      Fintype.card_coe] at u
    change _ * ok.card ≤ _
    apply (Nat.mul_le_mul_left _ u).trans
    rw [← pow_add,Fintype.card_fun]
    apply Nat.pow_le_pow_right Fintype.card_pos
    have hR := card_le_univ R
    omega
  · change _ * ok.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {A B C X I : Type*} {k t : ℕ}

def rowSwap [DecidableEq B] (b : B) (f : A → B) : Equiv.Perm (A × B) :=
  let u (p : A × B) := (p.1,Equiv.swap b (f p.1) p.2)
  Function.Involutive.toPerm u (by
    intro p
    simp [u,Equiv.swap_apply_self])

def shuffle [DecidableEq B] (b : B) (f : A → B) : Equiv.Perm (A × B → X) :=
  (rowSwap b f).arrowCongr (Equiv.refl _)

def join : ((A → X) × (A × C → X)) ≃ (A × Option C → X) where
  toFun p a := match a.2 with
    | none => p.1 a.1
    | some c => p.2 (a.1,c)
  invFun u := (fun x => u (x,none),fun x => u (x.1,some x.2))
  left_inv _ := rfl
  right_inv u := by
    funext p
    rcases p with ⟨a,_|c⟩ <;> rfl

variable [Fintype A] [Fintype B] [Fintype I] (R : I → X → Prop)

def Alone (b : B) (k : ℕ) (T : A × B → X) : Prop :=
  ∃ W ∈ traces R T, k ≤ W.card ∧ ∀ p ∈ W, p.2 = b

lemma moved [DecidableEq B] {b : B} {T : A × B → X} {f : A → B}
    (h : Alone R b k (shuffle b f T)) :
    ∃ W ∈ traces R T, k ≤ W.card ∧ ∀ p ∈ W, f p.1 = p.2 := by
  obtain ⟨S,hs,bd,one⟩ := h
  obtain ⟨i,hi⟩ := mem_traces.mp hs
  let W := marks fun p => R i (T p)
  have pin (p : A × B) (hp : p ∈ S) : rowSwap b f p ∈ W := by
    rw [← hi] at hp
    have hx := mem_marks.mp hp
    exact mem_marks.mpr hx
  refine ⟨W,mem_traces.mpr ⟨i,rfl⟩,bd.trans (card_le_card_of_injOn (rowSwap b f)
    pin (rowSwap b f).injective.injOn),?_⟩
  intro p hp
  have hs' : rowSwap b f p ∈ S := by
    rw [← hi]
    apply mem_marks.mpr
    change R i (T ((rowSwap b f).symm (rowSwap b f p)))
    rw [Equiv.symm_apply_apply]
    have hx := mem_marks.mp hp
    exact hx
  have u : Equiv.swap b (f p.1) p.2 = b := one _ hs'
  apply (Equiv.swap b (f p.1)).injective
  rw [u,Equiv.swap_apply_right]

variable [DecidableEq A] [DecidableEq B]

lemma isolated_few [Nonempty B] (b : B) (T : A × B → X)
    (few : (traces R T).card ≤ t) (gap : 2*t < Fintype.card B^k) :
    2*qty (fun f => Alone R b k (shuffle b f T)) < Fintype.card (A → B) := by
  let m := Fintype.card (A → B)
  let u := Fintype.card B^k
  have pos : 0 < u := Nat.pow_pos Fintype.card_pos
  let Q (W : Finset (A × B)) (f : A → B) := k ≤ W.card ∧ ∀ p ∈ W, f p.1 = p.2
  have small (W : Finset (A × B)) (_ : W ∈ traces R T) : qty (Q W) ≤ m/u := by
    by_cases hw : k ≤ W.card
    · apply (Nat.le_div_iff_mul_le pos).mpr
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (qty_mono fun _ h => h.2)).trans (qty_pins hw)
    · simp [qty_sum,Q,hw]
  have cover := qty_union (P:=fun f => Alone R b k (shuffle b f T)) Q
    (fun _ h => moved R h) small
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 cover)
  rw [← mul_assoc]
  have big : 2*(traces R T).card < u := lt_of_le_of_lt (Nat.mul_le_mul_left _ few) gap
  by_cases nz : 0 < m/u
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right big nz) (Nat.mul_div_le m u)
  · rw [show m/u = 0 from Nat.eq_zero_of_not_pos nz,mul_zero]
    exact Fintype.card_pos

lemma isolated_half [Nonempty X] [Fintype X] [Nonempty B] (b : B)
    (few : ∀ T : A × B → X, (traces R T).card ≤ t) (gap : 2*t < Fintype.card B^k) :
    2*qty (@Alone A B X I _ _ _ R b k) < Fintype.card (A × B → X) := by
  let P (T : A × B → X) (f : A → B) := Alone R b k (shuffle b f T)
  have h := sum_lt_sum_of_nonempty (univ_nonempty (α:=A × B → X))
    (fun T _ => isolated_few R b T (few T) gap)
  change ∑ T, 2*qty (P T) < ∑ _ : A × B → X, Fintype.card (A → B) at h
  rw [← mul_sum,qty_swap P] at h
  have eq (f : A → B) : qty (fun T => P T f) = qty (Alone R b k) :=
    qty_equiv (shuffle b f) _
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  rw [mul_left_comm,mul_comm (Fintype.card (A × B → X))] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem good_column [DecidableEq C] [Nonempty X] [Fintype X] [Fintype C] (b : Option C)
    (few : ∀ T : A × Option C → X, (traces R T).card ≤ t)
    (gap : 2*t < Fintype.card (Option C)^k) :
    ∃ a : A → X, 2*qty (fun z : A × C → X => Alone R b k (join (a,z))) <
      Fintype.card (A × C → X) := by
  have h := isolated_half R b few gap
  rw [← qty_equiv join,← Fintype.card_congr (join (A:=A) (X:=X) (C:=C)),
    Fintype.card_prod,qty_curry (fun a z => Alone R b k (join (a,z))),mul_sum] at h
  by_contra! bad
  apply h.not_ge
  have le := sum_le_sum (s:=univ) (fun a _ => bad a)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using le

end
end PairWitness
end

section
namespace ProperList
open Finset

private lemma first_terms (x n : ℕ) : (x+n+1)*x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x n,pow_succ (x+1) (n+1)]
    calc
      _ ≤ (x+(n+1)+1)*(x^n*x)+(n+1)*x^n := Nat.le_add_right _ _
      _ = (x+n+1)*x^n*(x+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma miss_half {c : ℕ} (hc : 0 < c) : 2*(c-1)^c ≤ c^c := by
  cases c with
  | zero => omega
  | succ x =>
    rw [Nat.succ_sub_one,pow_succ x,mul_left_comm]
    calc
      _ = (x+x)*x^x := by ring
      _ ≤ (x+x+1)*x^x := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ _ := first_terms x x

lemma miss_times {c a t : ℕ} (hc : 0 < c) (h : c*t ≤ a) :
    2^t*(c-1)^a ≤ c^a := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add c,← mul_assoc,pow_mul,pow_mul c,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (miss_half hc) _)
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

variable {V J I : Type*} [Fintype V] [Fintype J]

lemma count_avoiding [DecidableEq V] (R : Finset V) (j : J) (bad : Finset (V → J))
    (avoid : ∀ f ∈ bad, ∀ x ∈ R, f x ≠ j) :
    bad.card ≤ (Fintype.card J-1)^R.card *
      Fintype.card J^(Fintype.card V-R.card) := by
  classical
  let g : ↥bad → (↥R → {y : J // y ≠ j}) × ({x : V // x ∉ R} → J) :=
    fun f => (fun x => ⟨f.val x.val,avoid f.val f.property x.val x.property⟩,
      fun x => f.val x.val)
  have inj : Function.Injective g := by
    intro f h eq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ R
    · exact congrArg (fun v => (v.1 (⟨x,hx⟩ : ↥R)).val) eq
    · exact congrArg (fun v => v.2 (⟨x,hx⟩ : {x : V // x ∉ R})) eq
  have u := Fintype.card_le_of_injective g inj
  have neq : Fintype.card {y : J // y ≠ j} = Fintype.card J-1 := by
    rw [Fintype.card_subtype_compl (fun y => y = j),Fintype.card_subtype_eq]
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,neq,
    Fintype.card_subtype_compl (fun x => x ∈ R),Fintype.card_coe] at u
  exact u

theorem simultaneous [Fintype I] [Nonempty J] (sets : I → Finset V)
    (t a : ℕ) (size : Fintype.card J*t ≤ a)
    (few : Fintype.card I*Fintype.card J < 2^t) :
    ∃ paint : V → J, ∀ i, a ≤ (sets i).card →
      ∀ j, ∃ x ∈ sets i, paint x = j := by
  classical
  let c := Fintype.card J
  let b := c^Fintype.card V
  have hc : 0 < c := Fintype.card_pos
  have hb : 0 < b := Nat.pow_pos hc
  let bad := fun q : I × J => (univ : Finset (V → J)).filter fun f =>
    a ≤ (sets q.1).card ∧ ∀ x ∈ sets q.1, f x ≠ q.2
  have small (q : I × J) (_ : q ∈ (univ : Finset (I × J))) :
      (bad q).card ≤ b/2^t := by
    apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
    rw [mul_comm]
    by_cases ne : (bad q).Nonempty
    · obtain ⟨f,hf⟩ := ne
      have lo := (mem_filter.mp hf).2.1
      have bd := count_avoiding (sets q.1) q.2 (bad q) (fun _ h => (mem_filter.mp h).2.2)
      let n := (sets q.1).card
      calc
        _ ≤ 2^t*((c-1)^n*c^(Fintype.card V-n)) := Nat.mul_le_mul_left _ bd
        _ = (2^t*(c-1)^n)*c^(Fintype.card V-n) := (mul_assoc _ _ _).symm
        _ ≤ c^n * c^(Fintype.card V-n) := Nat.mul_le_mul_right _ (miss_times hc (size.trans lo))
        _ = b := by rw [← pow_add,Nat.add_sub_of_le (card_le_univ _)]
    · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
      exact Nat.zero_le _
  have union : (univ.biUnion bad).card < (univ : Finset (V → J)).card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul univ bad _ small)
    rw [card_univ,Fintype.card_prod,card_univ,Fintype.card_fun]
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    rw [mul_assoc]
    calc
      _ ≤ (Fintype.card I*c)*b := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ < 2^t*b := Nat.mul_lt_mul_of_pos_right few hb
      _ = b*2^t := mul_comm _ _
  obtain ⟨f,_,good⟩ := exists_mem_notMem_of_card_lt_card union
  refine ⟨f,fun i hi j => ?_⟩
  by_contra! skip
  exact good (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi,skip⟩⟩)

end ProperList
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A] {c k : ℕ}

lemma rare [Nonempty X] (P : X → Prop)
    (light : 2*Fintype.card A*qty P ≤ Fintype.card X) :
    Fintype.card (A → X) ≤ 2 * qty (fun f : A → X => ∀ i, ¬P (f i)) := by
  let Q (i : A) (f : A → X) := P (f i)
  let good (f : A → X) := ∀ i, ¬P (f i)
  have cov : ∀ f, ¬good f → ∃ i ∈ univ, Q i f := by
    intro f h
    by_contra! hn
    exact h fun i => hn i (mem_univ _)
  let N := Fintype.card X
  let m := Fintype.card (A → X)
  have pos : 0 < N := Fintype.card_pos
  have h := qty_union Q cov (n:=qty P*m/N) (fun i _ => by
    rw [Nat.le_div_iff_mul_le pos,mul_comm]
    exact (qty_small_coord P i).le)
  rw [card_univ] at h
  have bd : 2*qty (fun f => ¬good f) ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ pos
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)).trans
    calc
      _ = 2*Fintype.card A*(N*(qty P*m/N)) := by ring
      _ ≤ 2*Fintype.card A*(qty P*m) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ m*N := by rw [← mul_assoc,mul_comm m]; exact Nat.mul_le_mul_right _ light
  have split := qty_not good
  change m ≤ 2*qty good
  change _ = m at split
  omega

lemma mult_trials (w : X → ℕ) :
    (∑ x, w x)^Fintype.card A = ∑ f : A → X, ∏ a, w (f a) := by
  simpa only [prod_const,card_univ] using
    (Fintype.prod_sum (κ:=fun _ : A => X) (fun _ x => w x))

private lemma tail_rescale {S U n : ℕ} (pos : 0 < c)
    (scale : c*S ≤ (c-1)*U) (count : c*(k+1) ≤ n) :
    2^(k+1)*S^n ≤ U^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=n) pos)
  rw [mul_left_comm,← mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale n)).trans
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (ProperList.miss_times pos count)

theorem frequent (P : X → Prop) (pos : 0 < c)
    (dense : 2*Fintype.card X ≤ c*qty P) (count : c*(k+1) ≤ Fintype.card A) :
    Fintype.card (A → X) ≤ 2*qty (fun f : A → X => k ≤ qty (fun i => P (f i))) := by
  let w (x : X) : ℕ := if P x then 1 else 2
  let U := Fintype.card X
  let M := Fintype.card A
  let S := ∑ x, w x
  have step : S + qty P = 2*U := by
    unfold S U
    rw [qty_sum,← sum_add_distrib]
    have one : ∀ x, w x + (if P x then 1 else 0) = 2 := by
      intro x
      by_cases hx : P x <;> simp [w,hx]
    simp only [one,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm]
  have rate : c*S ≤ (c-1)*(2*U) := by
    have r := congrArg (fun n => c*n) step
    change 2*U ≤ c*qty P at dense
    rw [Nat.sub_mul,one_mul]
    exact Nat.le_sub_of_add_le (by simpa only [mul_add] using
      (Nat.add_le_add_left dense (c*S)).trans_eq (by simpa only [mul_add] using r))
  have est := tail_rescale pos rate count
  let good (f : A → X) := k ≤ qty (fun i => P (f i))
  let Z := marks (fun f => ¬good f)
  have val (f : A → X) : (∏ i, w (f i)) = 2^qty (fun i => ¬P (f i)) := by
    have eq (i : A) : w (f i) = 2^(if ¬P (f i) then (1:ℕ) else 0) := by
      by_cases h : P (f i) <;> simp [w,h]
    simp only [eq,prod_pow_eq_pow_sum]
    congr 1
    rw [qty_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : P (f i) <;> simp [h]
  have lo : Z.card*2^M ≤ 2^k*S^M := by
    rw [show S^M = ∑ f : A → X, ∏ i, w (f i) from mult_trials w,mul_sum]
    have bd (f : A → X) (hf : f ∈ Z) : 2^M ≤ 2^k*∏ i, w (f i) := by
      have bad : ¬k ≤ qty (fun i => P (f i)) := (mem_marks (p:=fun f => ¬good f)).mp hf
      rw [val,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [← show qty (fun i => P (f i)) + qty (fun i => ¬P (f i)) = M from
        qty_not (fun i => P (f i))]
      exact Nat.add_le_add_right (Nat.le_of_not_ge bad) _
    apply le_trans _ (sum_le_sum_of_subset (subset_univ Z))
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum bd
  have upper : 2*Z.card ≤ Fintype.card (A → X) := by
    apply Nat.le_of_mul_le_mul_right _ (by exact Nat.pow_pos (n:=M) (show 0 < 2 by decide))
    rw [mul_assoc,Fintype.card_fun,mul_comm (Fintype.card X^_)]
    apply (Nat.mul_le_mul_left 2 lo).trans
    rw [← mul_assoc,mul_comm (2:ℕ) (2^k),← pow_succ,← mul_pow]
    exact est
  change 2*qty (fun f => ¬good f) ≤ _ at upper
  have split := qty_not good
  change _ ≤ 2*qty good
  omega

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {A X I C : Type*} [Fintype I] [Fintype A] [Fintype C] [Fintype X]
    {k e D j : ℕ} (R : I → X → Prop)

omit [Fintype X] in
lemma alone_left (a : A → X) (z : A × C → X) (i : I)
    (big : k ≤ qty (fun p => R i (a p))) (clean : ∀ p, ¬R i (z p)) :
    Alone R none k (join (a,z)) := by
  let W := marks (fun p => R i (join (a,z) p))
  refine ⟨W,mem_traces.mpr ⟨i,rfl⟩,big.trans ?_,?_⟩
  · apply card_le_card_of_injOn (fun x : A => (x,none))
    · intro p hp
      have h := mem_marks.mp hp
      exact mem_marks.mpr h
    · exact (fun _ _ _ _ eq => congrArg Prod.fst eq)
  · rintro ⟨p,_|c⟩ hp
    · rfl
    · have h := mem_marks.mp hp
      exact (clean (p,c) h).elim

omit [Fintype X] in
lemma alone_right (a : A → X) (z : A × Unit → X) (i : I)
    (clean : ∀ p, ¬R i (a p)) (big : k ≤ qty (fun p => R i (z p))) :
    Alone R (some ()) k (join (a,z)) := by
  let W := marks (fun p => R i (join (a,z) p))
  refine ⟨W,mem_traces.mpr ⟨i,rfl⟩,big.trans ?_,?_⟩
  · apply card_le_card_of_injOn (fun x : A × Unit => (x.1,some x.2))
    · intro p hp
      have h := mem_marks.mp hp
      exact mem_marks.mpr h
    · exact fun _ _ _ _ eq => Prod.ext (congrArg (fun p : A × Option Unit => p.1) eq) (Subsingleton.elim _ _)
  · rintro ⟨p,_|c⟩ hp
    · have h := mem_marks.mp hp
      exact (clean p h).elim
    · rfl

variable [Nonempty X]

theorem net_at {n u : ℕ} (hn : 0 < n) (hu : 1 < u) (vc : dim R ≤ D)
    (lim : 2*(2*(32*n*u)+D).choose D < 2^(u/4))
    (mass : ∀ i, Fintype.card X ≤ 16*n*qty (R i)) :
    ∃ a : Fin (32*n*u) → X, ∀ i, ∃ p, R i (a p) := by
  let M := 32*n*u
  let t := (2*M+D).choose D
  have few (T : Fin M × Option Unit → X) : (traces R T).card ≤ t := by
    apply (padded_bound R T vc).trans
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_unit,mul_comm]
  have gap : 2*t < Fintype.card (Option Unit)^(u/4) := by
    rw [Fintype.card_option,Fintype.card_unit]
    exact lim
  obtain ⟨a,good⟩ := good_column R (some ()) few gap
  refine ⟨a,fun i => ?_⟩
  by_contra! bad
  have sz : 32*n*(u/4+1) ≤ Fintype.card (Fin M × Unit) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one]
    exact Nat.mul_le_mul_left _ (show u/4+1 ≤ u by omega)
  have freq := frequent (R i) (Nat.mul_pos (show 0 < 32 by decide) hn)
    (by have h : Fintype.card X ≤ 16*n*qty (R i) := mass i
        nlinarith only [h]) sz
  apply good.not_ge
  exact freq.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_right R a z i bad hz))

theorem net (j D : ℕ) (hd : 0 < D) (vc : dim R ≤ D)
    (mass : ∀ i, Fintype.card X ≤ 16*trials (side j)*qty (R i)) :
    ∃ a : Fin (budget D j) → X, ∀ i, ∃ p, R i (a p) := by
  apply net_at R (trials_pos j) _ vc (traces_small D (height j) hd) mass
  unfold blocks
  exact lt_of_lt_of_le (show 1 < 256*1*1 by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hd) (Nat.succ_pos _))

theorem pack_at [DecidableEq A] {n l : ℕ} (hl : 1 < l) (vc : dim R ≤ e)
    (size : Fintype.card A*l=n) (lim : 2*(n+1)^e < l^k)
    (light : ∀ i, 2*n*qty (R i) ≤ Fintype.card X) :
    ∃ a : A → X, ∀ i, qty (fun p => R i (a p)) ≤ k := by
  let C := Fin (l-1)
  have hc : Fintype.card (Option C) = l := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  have t : Fintype.card (A × Option C) = n := by
    rw [Fintype.card_prod,hc,size]
  have few (T : A × Option C → X) : (traces R T).card ≤ (n+1)^e := by
    have h := slots_bound R T vc
    rwa [t] at h
  have gap : 2*(n+1)^e < Fintype.card (Option C)^k := by
    rw [hc]
    exact lim
  obtain ⟨a,good⟩ := good_column R none few gap
  refine ⟨a,fun i => ?_⟩
  by_contra! bad
  have le : Fintype.card (A × C) ≤ n := by
    rw [← t,Fintype.card_prod A C,Fintype.card_prod A (Option C),Fintype.card_option]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h := rare (R i) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 le)).trans (light i))
  apply good.not_ge
  exact h.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_left R a z i bad.le hz))

theorem pack (j e : ℕ) (vc : dim R ≤ e)
    (light : ∀ i, 2*trials (side j)*qty (R i) ≤ Fintype.card X) :
    ∃ a : Grid (side j) → X, ∀ i, qty (fun p => R i (a p)) ≤ 8*(e+1) := by
  apply pack_at R (side_gt j) vc _ (dual_small e _ (side_gt j)) light
  rw [card_grid]
  unfold trials
  ring

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] {m d : ℕ}

abbrev Tickets (w : X → ℕ) := Σ x, Fin (w x)

lemma ticket_count (w : X → ℕ) : Fintype.card (Tickets w) = ∑ x, w x := by
  simp [Tickets,Fintype.card_sigma]

lemma ticket_hit (w : X → ℕ) (P : X → Prop) :
    qty (fun a : Tickets w => P a.1) = ∑ x, if P x then w x else 0 := by
  rw [qty_sum,Fintype.sum_sigma]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

variable (R : I → X → Prop)

def heavy (q : ℕ) : Prop :=
  ∃ w : X → ℕ, (∀ x, 0 < w x) ∧ ∀ i, (∑ x, w x) ≤ q * ∑ x, if R i x then w x else 0

def weight (f : Fin m → I) (x : X) : ℕ := 2^qty (fun i => R (f i) x)

omit [Fintype X] in
lemma weight_step (f : Fin m → I) (x : X) (i : I) :
    weight R (Fin.cons (α:=fun _ => I) i f) x =
      weight R f x + if R i x then weight R f x else 0 := by
  unfold weight
  rw [qty_sum,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [← qty_sum (fun j => R (f j) x)]
  by_cases h : R i x
  · rw [ite_eq_left h,ite_eq_left h,pow_add,pow_one,two_mul]
  · simp [h]

theorem rounds (avoid : ¬heavy R (2*d)) (m : ℕ) :
    ∃ f : Fin m → I,
      (2*d)^m * (∑ x, weight R f x) ≤ (2*d+1)^m * Fintype.card X := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp [weight,qty_sum]
  | succ m ih =>
    obtain ⟨f,h⟩ := ih
    have pos (x : X) : 0 < weight R f x := Nat.pow_pos (by decide)
    have step : ∃ i, 2*d*(∑ x, if R i x then weight R f x else 0) ≤ ∑ x, weight R f x := by
      by_contra! no
      exact avoid ⟨weight R f,pos,fun i => (no i).le⟩
    obtain ⟨i,hi⟩ := step
    refine ⟨Fin.cons (α:=fun _ => I) i f,?_⟩
    simp only [weight_step,sum_add_distrib]
    let a := ∑ x, weight R f x
    let b := ∑ x, if R i x then weight R f x else 0
    calc
      _ = (2*d)^m*(2*d*a+2*d*b) := by rw [pow_succ, mul_assoc,mul_add]
      _ ≤ (2*d)^m*(2*d*a+a) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)
      _ = (2*d+1)*((2*d)^m*a) := by ring
      _ ≤ (2*d+1)*((2*d+1)^m*Fintype.card X) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [pow_succ]; ring

theorem balance (hd : 0 < d) (avoid : ¬heavy R (2*d)) :
    ∃ (m : ℕ) (_ : 0 < m) (f : Fin m → I), ∀ x, d*qty (fun i => R (f i) x) ≤ 2*m := by
  let a := Fintype.card X+1
  obtain ⟨f,h⟩ := rounds R avoid (d*a)
  have h1 : (2*d+1)^(d*a) ≤ 2^a*(2*d)^(d*a) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (SignaturePool.factor_two d) a
  have total : (∑ x, weight R f x) ≤ 2^a*Fintype.card X := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d*a) (Nat.mul_pos (by decide) hd : 0 < 2*d))
    apply (h.trans (Nat.mul_le_mul_right _ h1)).trans
    exact le_of_eq (by ring)
  refine ⟨d*a,Nat.mul_pos hd (Nat.succ_pos _),f,fun x => ?_⟩
  have one := single_le_sum (s:=univ) (f:=weight R f) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have le : weight R f x < 2^(a+a) := by
    rw [pow_add]
    exact lt_of_le_of_lt (one.trans total) (Nat.mul_lt_mul_of_pos_left
      (lt_trans (show Fintype.card X < a by exact Nat.lt_succ_self _) Nat.lt_two_pow_self)
      (Nat.pow_pos (by decide)))
  have bd : qty (fun i => R (f i) x) < a+a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp le
  exact (Nat.mul_le_mul_left d bd.le).trans_eq (by ring)

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} (E : I → Finset X) {j D e k : ℕ}

lemma load_slots (a : Grid (side j) → I)
    (light : ∀ x, qty (fun p => x ∈ E (a p)) ≤ k) : Renders E j k := by
  let S (x : X) := marks fun p => x ∈ E (a p)
  choose g hg using fun x => asSlots (S x) (light x)
  have hl : 0 < side j := lt_trans (by decide) (side_gt j)
  let zero : Grid (side j) := (⟨0,hl⟩,⟨0,Nat.mul_pos (by decide) (Nat.pow_pos hl)⟩)
  refine ⟨fun p => (g p.1 p.2).getD zero,fun B h w => ?_⟩
  obtain ⟨x,hx,hit⟩ := h (a w)
  obtain ⟨b,hb⟩ := (hg x w).mp (mem_marks.mpr hit)
  refine ⟨(x,b),hx,?_⟩
  simp [hb]

variable [Fintype I] [Fintype X]

def primal := dim (fun i x => x ∈ E i)
def dual := dim (fun x i => x ∈ E i)

theorem alternatives [Nonempty X] (j : ℕ) (pos : 0 < D) (d1 : primal E ≤ D) (d2 : dual E ≤ e) :
    Split E D (8*(e+1)) j := by
  let R (i : I) (x : X) := x ∈ E i
  let n := trials (side j)
  by_cases h : heavy R (2*(4*n))
  · left
    obtain ⟨w,hw,hit⟩ := h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let : Nonempty (Tickets w) := ⟨⟨x,⟨0,hw x⟩⟩⟩
    let Q (i : I) (a : Tickets w) := R i a.1
    have vc : dim Q ≤ D := (dim_pull R id (fun a : Tickets w => a.1)).trans d1
    have mass (i : I) : Fintype.card (Tickets w) ≤ 16*trials (side j)*qty (Q i) := by
      change _ ≤ 16*trials (side j)*qty (fun a : Tickets w => R i a.1)
      rw [ticket_count,ticket_hit w (R i)]
      exact (hit i).trans (Nat.mul_le_mul_right _ (show 2*(4*n) ≤ 16*n by omega))
    obtain ⟨a,ok⟩ := net Q j D pos vc mass
    refine ⟨univ.image (fun p => (a p).1),card_image_le.trans (card_fin _).le,fun i => ?_⟩
    obtain ⟨p,hp⟩ := ok i
    exact ⟨(a p).1,mem_image.mpr ⟨p,mem_univ _,rfl⟩,hp⟩
  · right
    have hn : 0 < n := trials_pos j
    obtain ⟨m,hm,f,cap⟩ := balance R (Nat.mul_pos (by decide) hn) h
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    let Q (x : X) (p : Fin m) := R (f p) x
    have vc : dim Q ≤ e := (dim_pull (fun x i => R i x) id f).trans d2
    have light (x : X) : 2*trials (side j)*qty (Q x) ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      have u : 4*n*qty (Q x) ≤ 2*m := cap x
      change 2*n*qty (Q x) ≤ m
      nlinarith only [u]
    obtain ⟨a,ok⟩ := pack Q j e vc light
    exact load_slots E (fun p => f (a p)) ok

theorem first_pair [Nonempty X] [LinearOrder I]
    (inh : ∀ i, (E i).Nonempty) {d : ℕ} (d1 : primal E ≤ d) (d2 : dual E ≤ e) :
    ∃ (R : Finset X) (L : X → X → Finset X), R.card ≤ cells (d+1)+1 ∧
      (∀ x y, (L x y).card ≤ 64*((8*(e+1))*(8*(e+1)))*(cells (d+1)+1)) ∧
      Detects E R L := by
  apply via_splits E (Nat.succ_pos d) inh
  intro j A
  apply alternatives _ j (Nat.succ_pos d)
  · exact (dim_pull (fun i x => x ∈ E i) (fun i : ↥A => i.val) id).trans
      (d1.trans (Nat.le_succ d))
  · exact (dim_pull (fun x i => x ∈ E i) id (fun i : ↥A => i.val)).trans d2

theorem quadratic [Nonempty X] [LinearOrder I] (inh : ∀ i, (E i).Nonempty) :
    ∃ (R : Finset X) (L : X → X → Finset X), Detects E R L ∧ ∀ B,
      (fires R L B).card ≤ 2^35*(primal E+1)*(dual E+1)^2*(1+B.card^2) := by
  let d := primal E+1
  let a := dual E+1
  obtain ⟨R,L,base,lim,all⟩ := first_pair E inh le_rfl le_rfl
  refine ⟨R,L,all,fun B => ?_⟩
  apply (fires_bound base lim B).trans
  have h : cells d+1 ≤ 2^23*d := by
    have hd : 0 < d := Nat.succ_pos _
    unfold cells
    omega
  have z : 1 ≤ a^2 := Nat.pow_pos (Nat.succ_pos _)
  have extra : 2^23*d ≤ 2^35*d*a^2 := calc
    _ ≤ 2^35*d := Nat.mul_le_mul_right d (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ z
  apply (Nat.add_le_add (h.trans extra) (Nat.mul_le_mul_left B.card (Nat.mul_le_mul_left B.card
    (Nat.mul_le_mul_left (64*((8*a)*(8*a))) h)))).trans
  change _ ≤ 2^35*d*a^2*(1+B.card^2)
  exact le_of_eq (by ring)

end
end PairWitness
end

section
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] {k u : ℕ}

omit [DecidableEq A] [Fintype B] in
lemma events {P : A → Prop} (T : Finset B) (Q : B → A → Prop)
    (cover : ∀ a, P a → ∃ b ∈ T, Q b a) (hu : 0 < u)
    (small : ∀ b ∈ T, u*T.card*qty (Q b) ≤ Fintype.card A) :
    u*qty P ≤ Fintype.card A := by
  by_cases pos : 0 < T.card
  · have h := qty_union Q cover (n:=Fintype.card A/(u*T.card)) (fun b hb => by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hu pos),mul_comm]
      exact small b hb)
    apply (Nat.mul_le_mul_left u h).trans
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  · have z : qty P = 0 := by
      apply card_eq_zero.mpr
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨a,ha⟩
      obtain ⟨b,hb,_⟩ := cover a (mem_marks.mp ha)
      exact pos (card_pos.mpr ⟨b,hb⟩)
    simp [z]

lemma specified (P : B → Prop) (T : Finset A) :
    Fintype.card B^T.card*qty (fun f : A → B => ∀ i ∈ T, P (f i)) ≤
      qty P^T.card*Fintype.card (A → B) := by
  let ok := marks (fun f : A → B => ∀ i ∈ T, P (f i))
  let g : ↥ok → (↥T → ↥(marks P)) × ({i : A // i ∉ T} → B) :=
    fun v => (fun i => ⟨v.val i.val,mem_marks.mpr ((mem_marks.mp v.property) _ i.property)⟩,
      fun i => v.val i.val)
  have inj : Function.Injective g := by
    intro f h eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrArg (fun z => (z.1 ⟨i,hi⟩).val) eq
    · exact congrArg (fun z => z.2 ⟨i,hi⟩) eq
  have b := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_coe,Fintype.card_subtype_compl (fun i => i ∈ T),Fintype.card_coe] at b
  apply (Nat.mul_le_mul_left _ b).trans
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (card_le_univ T),Fintype.card_fun]
  exact le_rfl

omit [Fintype A] [Fintype B] [DecidableEq A] in
lemma ratio {n : ℕ} (k : ℕ) : k^k*n.choose k ≤ (8*n)^k := by
  by_cases hk : 0 < k
  · by_cases fit : k ≤ n
    · let d := n/k+1
      have hi : n ≤ d*k := by rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hk).le
      have step : k*d ≤ 2*n := by
        unfold d
        rw [Nat.mul_succ]
        have := Nat.mul_div_le n k
        omega
      apply (Nat.mul_le_mul_left _ (SignaturePool.ratio_upper (Nat.succ_pos _) hi)).trans
      rw [← mul_pow]
      apply Nat.pow_le_pow_left
      change k*(4*d) ≤ 8*n
      nlinarith only [step]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le fit)]
  · simp [Nat.eq_zero_of_not_pos hk]

lemma many_hits [Nonempty B] (P : B → Prop) (k : ℕ) :
    Fintype.card B^k*qty (fun f : A → B => k ≤ qty (fun i => P (f i))) ≤
      (Fintype.card A).choose k*(qty P^k*Fintype.card (A → B)) := by
  let Q (T : Finset A) (f : A → B) := ∀ i ∈ T, P (f i)
  let C := powersetCard k (univ : Finset A)
  have cov (f : A → B) (bad : k ≤ qty (fun i => P (f i))) : ∃ T ∈ C, Q T f := by
    obtain ⟨T,sub,eq⟩ := exists_subset_card_eq bad
    exact ⟨T,mem_powersetCard_univ.mpr eq,fun _ h => (mem_marks (p:=fun i => P (f i))).mp (sub h)⟩
  have le := qty_union Q cov
    (n:=qty P^k * Fintype.card (A → B) / Fintype.card B^k) (fun T ht => by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos Fintype.card_pos),mul_comm,
        ← mem_powersetCard_univ.mp ht]
      exact specified _ _)
  apply (Nat.mul_le_mul_left _ le).trans
  rw [mul_left_comm,show C.card = (Fintype.card A).choose k by rw [card_powersetCard,card_univ]]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem overload [Nonempty B] (P : B → Prop) (hk : 0 < k)
    (room : u*(8*Fintype.card A)*qty P ≤ k*Fintype.card B) :
    u^k*qty (fun f : A → B => k ≤ qty (fun i => P (f i))) ≤ Fintype.card (A → B) := by
  let C := (Fintype.card A).choose k
  let M := Fintype.card (A → B)
  let T := Fintype.card B
  let W := qty (fun f : A → B => k ≤ qty (fun i => P (f i)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (Nat.mul_pos hk Fintype.card_pos : 0 < k*T))
  calc
    _ = (u^k*k^k)*(T^k*W) := by rw [mul_pow]; unfold W T; ring
    _ ≤ (u^k*k^k)*(C*(qty P^k*M)) := Nat.mul_le_mul_left _ (many_hits P k)
    _ = u^k*(k^k*C)*qty P^k*M := by ring
    _ ≤ u^k*(8*Fintype.card A)^k*qty P^k*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ratio k)))
    _ = (u*(8*Fintype.card A)*qty P)^k*M := by simp only [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left room k)

end
end PairWitness.Sparse
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [Nonempty X]
variable {n m u p v : ℕ}

def bad (R : A → X → Prop) (m : ℕ) (f : Fin n → X) :=
  ∃ a, m ≤ qty (fun i => R a (f i))

lemma few (R : A → X → Prop) (hm : 0 < m)
    (room : ∀ a, u*(8*n)*qty (R a) ≤ m*Fintype.card X)
    (how : 3*Fintype.card A ≤ u^m) :
    3*qty (bad (n:=n) R m) ≤ Fintype.card (Fin n → X) := by
  apply Sparse.events (univ : Finset A)
    (fun a f => m ≤ qty (fun i => R a (f i))) _ (by decide)
  · intro a _
    rw [card_univ]
    apply (Nat.mul_le_mul_right _ how).trans
    apply Sparse.overload _ hm
    rw [Fintype.card_fin]
    exact room _
  rintro f ⟨a,h⟩
  exact ⟨a,mem_univ _,h⟩

theorem avoid_both (R : A → X → Prop) (T : B → X → Prop) (hm : 0 < m) (hp : 0 < p)
    (first : ∀ a, u*(8*n)*qty (R a) ≤ m*Fintype.card X)
    (second : ∀ b, v*(8*n)*qty (T b) ≤ p*Fintype.card X)
    (how : 3*Fintype.card A ≤ u^m) (more : 3*Fintype.card B ≤ v^p) :
    ∃ f : Fin n → X, (∀ a, qty (fun i => R a (f i)) < m) ∧
      ∀ b, qty (fun i => T b (f i)) < p := by
  by_contra! wrong
  have le : qty (fun f : Fin n → X => ¬bad R m f) ≤ qty (bad (n:=n) T p) := by
    apply qty_mono
    intro f hf
    exact wrong f (fun a => lt_of_not_ge fun hi => hf ⟨a,hi⟩)
  have x := few R hm first how
  have y := few T hp second more
  have total := qty_not (bad (n:=n) R m)
  have pos : 0 < Fintype.card (Fin n → X) := Fintype.card_pos
  omega

end
end MultipleSamples
end

section
namespace MultipleSamples
open Finset PairWitness ThinContainers
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {m p n u v k W M b H : ℕ}

def mark (R : X → Y → Prop) (z : Fin k × Y) (f : Fin k → X) := R (f z.1) z.2

def fits {C : Finset (Finset X)} (t : Fin k → ↥C) (f : Fin k → X) :=
  ∀ i, f i ∈ (t i).val

lemma volume {C : Finset (Finset X)} (cap : ∀ a ∈ C, a.card ≤ b) (t : Fin k → ↥C) :
    qty (fits t) ≤ b^k := by
  have same : marks (fits t) = Fintype.piFinset (fun i => (t i).val) := by
    ext f
    exact mem_marks.trans Fintype.mem_piFinset.symm
  unfold qty
  rw [same,Fintype.card_piFinset]
  apply le_trans (prod_le_prod (s:=univ) (g:=fun _ => b)
    (fun i _ => cap _ (t i).property))
  rw [prod_const,card_fin]

variable [Nonempty X] (R : X → Y → Prop)

omit [Fintype Y] in
lemma mass (sz : Fintype.card X = M*W) (depth : ∀ y, qty (fun x => R x y) ≤ W)
    (z : Fin k × Y) : M*qty (mark R z) ≤ Fintype.card (Fin k → X) := by
  have pos : 0 < W := Nat.pos_of_mul_pos_left (sz ▸ Fintype.card_pos : 0 < M*W)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,mul_comm W,← sz]
  apply le_trans (qty_small_coord (fun x => R x z.2) z.1).le
  exact Nat.mul_le_mul_right _ (depth _)

theorem simultaneous (sz : Fintype.card X = M*W) (depth : ∀ y, qty (fun x => R x y) ≤ W)
    {C : Finset (Finset X)} (how : C.card ≤ H) (cap : ∀ a ∈ C, a.card ≤ b*M)
    (hm : 0 < m) (hp : 0 < p)
    (cost : u*(8*n) ≤ m*M) (room : v*(8*n)*b^k ≤ p*W^k)
    (small : 3*(k*Fintype.card Y) ≤ u^m) (few : 3*H^k ≤ v^p) :
    ∃ f : Fin n → Fin k → X,
      (∀ z : Fin k × Y, qty (fun a => mark R z (f a)) < m) ∧
      ∀ t : Fin k → ↥C, qty (fun a => fits t (f a)) < p := by
  apply avoid_both (u:=u) (v:=v) _ _ hm hp
  · intro z
    apply (Nat.mul_le_mul_right _ cost).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (mass R sz depth z)
  · intro t
    apply (Nat.mul_le_mul_left _ (volume cap t)).trans
    rw [Fintype.card_fun,Fintype.card_fin,sz,mul_comm M,mul_pow,mul_pow,← mul_assoc _ (b^k),← mul_assoc p]
    exact Nat.mul_le_mul_right _ room
  · rwa [Fintype.card_prod,Fintype.card_fin]
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left how _)) few

end
end MultipleSamples
end
