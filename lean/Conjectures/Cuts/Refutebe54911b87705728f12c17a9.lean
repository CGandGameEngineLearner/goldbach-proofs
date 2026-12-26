import Mathlib

namespace Seed
open Finset
open scoped Classical
abbrev Tuple (r : ℕ) (V : Type) := Fin r → V
noncomputable def sees {r : ℕ} {V : Type} (v : V) (x : Tuple r V) : Bool :=
  decide (∃ j, x j = v)
def cls (r : ℕ) (V : Type) : Set (Tuple r V → Bool) :=
  {f | f = (fun _ => false) ∨ ∃ v : V, f = sees v}
def vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
def real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
  ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
def clean {r : ℕ} {V : Type} (n : ℕ) (P : Tuple r V → V) : Prop :=
  ∀ S : Finset (Tuple r V), S.Nonempty → S.card ≤ n →
    ¬ (∀ x ∈ S, ∃ y ∈ S, ∃ i, x i = P y)
def escape {r : ℕ} {V : Type} (n : ℕ) (P : Tuple r V → V) : Prop :=
  ∀ S : Finset (Tuple r V), S.Nonempty → S.card ≤ n →
    ∃ x ∈ S, ∀ y ∈ S, ∀ i, y i ≠ P x
end Seed

namespace Seed
open Finset

namespace Memory
noncomputable section
open scoped Classical

def shadeCount (r n : ℕ) := (∑ t : Fin (n+1), r^t.val) * r + 1
abbrev Color (r n : ℕ) := Fin (shadeCount r n)
abbrev Vertex (r n : ℕ) :=
  {m : Fin (n+1) → Finset (Color r n) // ∀ t, (m t).card ≤ r^t.val}
abbrev Input (r n : ℕ) := Fin r → Vertex r n

variable {r n : ℕ}

def layer (x : Input r n) (t : Fin (n+1)) : Finset (Color r n) :=
  univ.biUnion (fun i : Fin r => (x i).val t)

lemma bound (x : Input r n) (t : Fin (n+1)) : (layer x t).card ≤ r^t.val * r := by
  calc
    _ ≤ ∑ i : Fin r, ((x i).val t).card := card_biUnion_le
    _ ≤ ∑ _i : Fin r, r^t.val := sum_le_sum (fun i _ => (x i).property t)
    _ = _ := by simp [mul_comm]

def seen (x : Input r n) : Finset (Color r n) := univ.biUnion (layer x)

lemma fresh (x : Input r n) : ∃ c : Color r n, c ∉ seen x := by
  have h : (seen x).card < shadeCount r n := by
    calc
      _ ≤ ∑ t : Fin (n+1), (layer x t).card := card_biUnion_le
      _ ≤ ∑ t : Fin (n+1), r^t.val*r := sum_le_sum (fun t _ => bound x t)
      _ < _ := by rw [← Finset.sum_mul]; exact Nat.lt_succ_self _
  by_contra! hn
  have he : seen x = univ := Finset.eq_univ_of_forall hn
  rw [he, Finset.card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

def clr (x : Input r n) : Color r n := (fresh x).choose

def record (x : Input r n) (t : Fin (n+1)) : Finset (Color r n) :=
  if t.val = 0 then {clr x} else layer x ⟨t.val-1, by omega⟩

def push (x : Input r n) : Vertex r n := ⟨record x, by
  intro t
  unfold record
  split
  next h => simp [h]
  next h =>
    apply (bound x ⟨t.val-1, by omega⟩).trans
    change r^(t.val-1) * r ≤ r^t.val
    rw [← pow_succ, show t.val - 1 + 1 = t.val by omega]⟩

lemma push_zero (x : Input r n) : clr x ∈ (push x).val 0 := by
  simp [push, record]

lemma succ_layer (x : Input r n) (d : ℕ) (hd : d+1 < n+1) :
    (push x).val ⟨d+1,hd⟩ = layer x ⟨d, by omega⟩ := by
  simp [push, record]

lemma avoid (x : Input r n) (d : ℕ) (hd : d+1 < n+1) :
    clr x ∉ (push x).val ⟨d+1,hd⟩ := by
  rw [succ_layer]
  exact fun h => (fresh x).choose_spec (mem_biUnion.mpr ⟨⟨d, by omega⟩, mem_univ _, h⟩)

lemma escapes (K : Finset (Input r n)) (hne : K.Nonempty) (hcard : K.card ≤ n) :
    ∃ x ∈ K, ∀ y ∈ K, ∀ i, y i ≠ push x := by
  by_contra! h
  have steps (a : ↥K) : ∃ b : ↥K, ∃ i, b.val i = push a.val := by
    obtain ⟨y, hy, i, hi⟩ := h a.val a.property
    exact ⟨⟨y,hy⟩, i, hi⟩
  let g : ↥K → ↥K := fun a => (steps a).choose
  obtain ⟨a, ha⟩ := hne
  let seq : ℕ → ↥K := fun j => (g^[j]) ⟨a,ha⟩
  have adv (m : ℕ) : ∃ i, (seq (m+1)).val i = push (seq m).val := by
    rw [show seq (m+1) = g (seq m) from Function.iterate_succ_apply' g m _]
    exact (steps (seq m)).choose_spec
  have remember (l d : ℕ) (hd : d < n+1) :
      clr (seq l).val ∈ (push (seq (l+d)).val).val ⟨d,hd⟩ := by
    induction d with
    | zero => exact push_zero _
    | succ d ih =>
      rw [succ_layer]
      obtain ⟨i,hi⟩ := adv (l+d)
      refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
      change clr (seq l).val ∈ ((seq (l+d+1)).val i).val ⟨d, by omega⟩
      rw [hi]
      exact ih (by omega)
  have apart (i j : ℕ) (hij : i < j) (hj : j < n+1) : seq i ≠ seq j := by
    intro he
    let d := j-i-1
    have hd : d+1 < n+1 := by omega
    have hm := remember i (d+1) hd
    rw [show i+(d+1) = j by omega, ← he] at hm
    exact avoid (seq i).val d hd hm
  have hinj : Function.Injective (fun i : Fin (n+1) => seq i.val) := by
    intro i j hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (apart _ _ hlt j.isLt hij).elim
    · exact he
    · exact (apart _ _ hgt i.isLt hij.symm).elim
  have hl := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hl
  omega

end
end Memory

theorem graph (r n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (P : (Fin r → V) → V), escape n P := by
  classical
  exact ⟨Memory.Vertex r n, inferInstance, ⟨⟨fun _ => ∅, fun t => by simp⟩⟩,
    Memory.push, Memory.escapes⟩

end Seed

namespace Seed
open Finset

theorem vcBound {d r : ℕ} (V : Type) [Fintype V] (hr : r < 2^d) : vc (Tuple r V) (cls r V) d := by
  classical
  intro D sh
  by_contra h
  have hpos : 0 < D.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  let B := D.erase x
  let trVC := fun i : Fin r => B.filter (fun y => sees (x i) y = true)
  have sub : B.powerset ⊆ (univ : Finset (Fin r)).image trVC := by
    intro T hT
    have tB := mem_powerset.mp hT
    obtain ⟨g,hg,e⟩ := sh (fun y => decide (y ∈ insert x T))
    have gx : g x = true := (e x hx).trans (decide_eq_true (mem_insert_self _ _))
    change g = (fun _ => false) ∨ ∃ v : V, g = sees v at hg
    rcases hg with rfl|⟨v,rfl⟩
    · exact False.elim (Bool.false_ne_true gx)
    unfold sees at gx
    obtain ⟨i,iv⟩ := of_decide_eq_true gx
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    ext y
    change y ∈ B.filter (fun u => sees (x i) u = true) ↔ y ∈ T
    rw [mem_filter,iv]
    constructor
    · rintro ⟨hy,sy⟩
      obtain ⟨ne,hd⟩ := mem_erase.mp hy
      exact (mem_insert.mp (of_decide_eq_true ((e y hd).symm.trans sy))).resolve_left ne
    · intro hy
      have hb := tB hy
      exact ⟨hb,(e y (mem_erase.mp hb).2).trans (decide_eq_true (mem_insert_of_mem hy))⟩
  have low := (card_le_card sub).trans card_image_le
  rw [card_powerset,card_univ,Fintype.card_fin] at low
  have le : d ≤ B.card := by
    rw [show B = D.erase x from rfl,card_erase_of_mem hx]
    omega
  exact hr.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) le).trans low)

theorem params (A : ℕ) : ∃ d r : ℕ, 0 < d ∧ A*d + 1 ≤ r ∧ r < 2^d := by
  let n := 2*A+2
  refine ⟨n+n,A*(n+n)+1,by unfold n; omega,le_rfl,?_⟩
  rw [pow_add]
  have h : n < 2^n := Nat.lt_two_pow_self
  exact lt_of_lt_of_le (show A*(n+n)+1 < n*n by unfold n; nlinarith)
    (Nat.mul_le_mul h.le h.le)

end Seed

namespace Seed
open Finset
open scoped Classical

variable {r n : ℕ} {V : Type} {P : Tuple r V → V}

private lemma chooseNegative (hp : escape n P) (v₀ : V)
    {T : Finset (Tuple r V × Bool)} (hn : T.card ≤ n)
    (hf : ∀ x b, (x,b) ∈ T → b = false) :
    ∃ v : V, (v = v₀ ∨ ∃ x, (x,false) ∈ T ∧ v = P x) ∧
      ∀ x b, (x,b) ∈ T → sees v x = b := by
  by_cases h : T.Nonempty
  · obtain ⟨x,hx,hout⟩ := hp (T.image Prod.fst) (h.image Prod.fst)
      (card_image_le.trans hn)
    obtain ⟨⟨y,b⟩,hy,rfl⟩ := mem_image.mp hx
    refine ⟨P y,Or.inr ⟨y,?_,rfl⟩,?_⟩
    · have hb := hf y b hy
      subst b
      exact hy
    · intro z c hz
      rw [hf z c hz]
      have hne : ¬ ∃ i, z i = P y := by
        rintro ⟨i,hi⟩
        exact hout z (mem_image_of_mem Prod.fst hz) i hi
      simp [sees,hne]
  · refine ⟨v₀,Or.inl rfl,?_⟩
    intro x b hx
    exact (h ⟨(x,b),hx⟩).elim

theorem learner {r n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (P : Tuple r V → V) (he : escape n P) :
    ∃ (L : Finset (Tuple r V × Bool) → Tuple r V → Bool) (v : V),
      (∀ T, real (Tuple r V) (cls r V) T → L T ∈ cls r V ∧
        ∀ x b, (x,b) ∈ T → L T x = b) ∧
      ∀ T : Finset (Tuple r V × Bool), T.card ≤ n →
        (∀ x b, (x,b) ∈ T → b = false) →
        ∃ u, (u = v ∨ u ∈ (T.image Prod.fst).image P) ∧ L T = sees u := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have aux (T : Finset (Tuple r V × Bool)) :
      ∃ f : Tuple r V → Bool,
        (real (Tuple r V) (cls r V) T → f ∈ cls r V ∧
          ∀ x b, (x,b) ∈ T → f x = b) ∧
        (T.card ≤ n → (∀ x b, (x,b) ∈ T → b = false) →
          ∃ u, (u = v ∨ u ∈ (T.image Prod.fst).image P) ∧ f = sees u) := by
    by_cases small : T.card ≤ n ∧ ∀ x b, (x,b) ∈ T → b = false
    · obtain ⟨u,hu,hfit⟩ := chooseNegative he v small.1 small.2
      refine ⟨sees u,fun _ => ⟨Or.inr ⟨u,rfl⟩,hfit⟩,fun _ _ => ⟨u,?_,rfl⟩⟩
      rcases hu with h | ⟨x,hx,rfl⟩
      · exact Or.inl h
      · exact Or.inr (mem_image_of_mem P (mem_image_of_mem Prod.fst hx))
    · by_cases hr : real (Tuple r V) (cls r V) T
      · obtain ⟨f,hf,hfit⟩ := hr
        exact ⟨f,fun _ => ⟨hf,hfit⟩,fun h h' => (small ⟨h,h'⟩).elim⟩
      · exact ⟨fun _ => false,fun h => (hr h).elim,fun h h' => (small ⟨h,h'⟩).elim⟩
  exact ⟨fun T => (aux T).choose, v, fun T => (aux T).choose_spec.1,
    fun T => (aux T).choose_spec.2⟩

end Seed

namespace Seed
open Finset

/-- Put all possible predictions' indices into one test example. -/
theorem listValues {V : Type} {r : ℕ} (v : V) (s : Finset V) (hs : s.card ≤ r) :
    ∃ x : Tuple r V, ∀ u ∈ s, sees u x = true := by
  classical
  let x : Tuple r V := fun i =>
    if h : i.val < s.card then (s.equivFin.symm ⟨i.val,h⟩).val else v
  refine ⟨x,?_⟩
  intro u hu
  let j := s.equivFin ⟨u,hu⟩
  apply decide_eq_true
  refine ⟨⟨j.val,lt_of_lt_of_le j.isLt hs⟩,?_⟩
  dsimp only [x]
  rw [dite_eq_left j.isLt]
  change (s.equivFin.symm (s.equivFin ⟨u,hu⟩)).val = u
  rw [Equiv.symm_apply_apply]

end Seed
open Seed Finset

theorem Conjectures.Cuts.Refutebe54911b87705728f12c17a9 : ¬ (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  exact ∃ A : ℕ, 0 < A ∧ ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d : ℕ),
    0 < d → vc X H d →
    ∀ L : Finset (X × Bool) → X → Bool,
      (∀ T, real X H T → L T ∈ H ∧ ∀ x b, (x,b) ∈ T → L T x = b) →
      ∀ S, real X H S →
        ∃ K : Finset (X × Bool), K ⊆ S ∧ K.card ≤ A*d ∧
          ∃ w : Finset (X × Bool) → ℝ,
            (∀ T ∈ K.powerset, 0 ≤ w T) ∧ (∑ T ∈ K.powerset, w T) = 1 ∧
            ∀ x b, (x,b) ∈ S →
              (3:ℝ)/4 ≤ ∑ T ∈ K.powerset, if L T x = b then w T else 0) := by
  classical
  rintro ⟨A,_,hyp⟩
  obtain ⟨d,r,hd,hr,rd⟩ := params A
  obtain ⟨V,fin,ne,P,he⟩ := graph r (A*d)
  let : Fintype V := fin
  let : Nonempty V := ne
  obtain ⟨L,v,fit,neg⟩ := learner P he
  let S : Finset (Tuple r V × Bool) := univ.image (fun x => (x,false))
  have zero (x : Tuple r V) (b : Bool) (h : (x,b) ∈ S) : b = false := by
    obtain ⟨y,_,e⟩ := mem_image.mp h
    exact (congrArg Prod.snd e).symm
  have realS : Seed.real (Tuple r V) (cls r V) S :=
    ⟨fun _ => false,Or.inl rfl,fun x b h => (zero x b h).symm⟩
  obtain ⟨K,hK,hk,w,_,_,hw⟩ :=
    hyp (Tuple r V) (cls r V) d hd (vcBound V rd) L fit S realS
  let U := insert v ((K.image Prod.fst).image P)
  have small : U.card ≤ r := by
    have h₁ : ((K.image Prod.fst).image P).card ≤ K.card :=
      card_image_le.trans card_image_le
    exact (card_insert_le _ _).trans ((Nat.succ_le_succ (h₁.trans hk)).trans hr)
  obtain ⟨x,hx⟩ := listValues v U small
  have wrong (T : Finset (Tuple r V × Bool)) (hT : T ∈ K.powerset) : L T x = true := by
    have sub := mem_powerset.mp hT
    obtain ⟨u,hu,eq⟩ := neg T ((card_le_card sub).trans hk)
      (fun a b h => zero a b (hK (sub h)))
    rw [eq]
    apply hx
    rcases hu with rfl|hu
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (image_mono P (image_mono Prod.fst sub) hu)
  have hh := hw x false (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  have z : (∑ T ∈ K.powerset, if L T x = false then w T else 0) = (0:ℝ) := by
    refine sum_eq_zero fun T hT => ?_
    rw [wrong T hT]
    simp
  rw [z] at hh
  norm_num at hh
