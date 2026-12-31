import Mathlib

namespace Contact342

abbrev V := Fin 8 → ℤ
def lat (x : V) : Prop := (4 : ℤ) ∣ ∑ i, x i ∧ ∀ i j, x i % 2 = x j % 2
def root (x : V) : Prop := (∑ i, x i ^ 2) = 8 ∧ lat x
def level (k : ℤ) (x : V) := root x ∧ x 0 + x 1 = k
def top : V := ![2,2,0,0,0,0,0,0]

def digits (p : ℤ) : List ℤ := if p = 0 then [-2,0,2] else [-1,1]

def put {n : ℕ} (a : ℤ) (x : Fin n → ℤ) : Fin (n+1) → ℤ :=
  Fin.cons a x

def gen (p : ℤ) : (n : ℕ) → ℤ → List (Fin n → ℤ)
  | 0, b => if b = 0 then [fun _ => 0] else []
  | n+1, b => if b < 0 then [] else
    (digits p).flatMap fun a => (gen p n (b - a*a)).map (put a)

lemma unique (p : ℤ) (n : ℕ) (b : ℤ) : (gen p n b).Nodup := by
  induction n generalizing b with
  | zero => rw [gen]; split <;> simp
  | succ n ih =>
    rw [gen]
    split
    · exact List.nodup_nil
    have hd : (digits p).Nodup := by unfold digits; split <;> decide
    apply List.nodup_flatMap.mpr
    refine ⟨fun a _ => (ih _).map ?_, hd.imp ?_⟩
    · intro x y h
      funext i
      simpa [put] using congrFun h i.succ
    · intro a c hac z hz hw
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨v, _, e⟩ := List.mem_map.mp hw
      exact hac (by simpa [put] using (congrFun e 0).symm)

lemma spec (p : ℤ) (hp : p = 0 ∨ p = 1) (n : ℕ) (b : ℤ) (hb : b ≤ 8)
    (x : Fin n → ℤ) :
    x ∈ gen p n b ↔ (∑ i, x i ^ 2) = b ∧ ∀ i, x i % 2 = p := by
  induction n generalizing b with
  | zero =>
    have e : x = fun _ => 0 := by funext i; exact Fin.elim0 i
    rw [gen]
    split <;> simp_all [eq_comm]
  | succ n ih =>
    have hn : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [gen]
    split
    · simp only [List.not_mem_nil, false_iff, not_and]; intros; omega
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨hs, he⟩ := (ih _ (by nlinarith [sq_nonneg a]) y).mp hy
      constructor
      · rw [Fin.sum_univ_succ]; simp [put, hs]; nlinarith
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp [put]
          rcases hp with rfl | rfl <;> simp [digits] at ha <;> omega
        | succ j => simpa [put] using he j
    · rintro ⟨hs, he⟩
      rw [Fin.sum_univ_succ] at hs
      have ht : 0 ≤ ∑ i : Fin n, x i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hu : x 0 ≤ 2 := by by_contra! h; nlinarith
      have hl : -2 ≤ x 0 := by by_contra! h; nlinarith
      refine ⟨x 0, ?_, List.mem_map.mpr ⟨fun i => x i.succ, ?_, Fin.cons_self_tail x⟩⟩
      · have := he 0
        rcases hp with rfl | rfl <;> simp [digits] <;> omega
      · apply (ih _ (by nlinarith [sq_nonneg (x 0)]) _).mpr
        exact ⟨by nlinarith, fun i => he i.succ⟩

def total (x : V) := x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7
lemma total_eq (x : V) : total x = ∑ i, x i := by
  simp [total, Fin.sum_univ_succ, add_assoc]

def roots : List V := (gen 0 8 8 ++ gen 1 8 8).filter fun x => total x % 4 == 0
def slab (k : ℤ) := roots.filter fun x => x 0 + x 1 == k

lemma roots_nd : roots.Nodup := by
  apply List.Nodup.filter
  apply (unique _ _ _).append (unique _ _ _)
  intro x hx hy
  have h := ((spec 0 (.inl rfl) 8 8 le_rfl x).mp hx).2 0
  have g := ((spec 1 (.inr rfl) 8 8 le_rfl x).mp hy).2 0
  omega

lemma roots_mem (x : V) : x ∈ roots ↔ root x := by
  simp only [roots, List.mem_filter, List.mem_append, spec 0 (.inl rfl) 8 8 le_rfl,
    spec 1 (.inr rfl) 8 8 le_rfl, beq_iff_eq, total_eq]
  constructor
  · rintro ⟨(⟨h,e⟩ | ⟨h,e⟩), d⟩ <;> exact ⟨h,Int.dvd_iff_emod_eq_zero.mpr d,fun i j => (e i).trans (e j).symm⟩
  · rintro ⟨h,d,e⟩
    refine ⟨?_, Int.dvd_iff_emod_eq_zero.mp d⟩
    rcases show x 0 % 2 = 0 ∨ x 0 % 2 = 1 by omega with u | u
    · exact .inl ⟨h, fun i => (e i 0).trans u⟩
    · exact .inr ⟨h, fun i => (e i 0).trans u⟩

lemma slab_mem (k : ℤ) (x : V) : x ∈ slab k ↔ level k x := by
  simp [slab, roots_mem, level]

lemma card (l : List V) (nd : l.Nodup) (P : V → Prop) (h : ∀ x, x ∈ l ↔ P x) :
    Nat.card {x // P x} = l.length := by
  classical
  let e : {x // P x} ≃ ↥l.toFinset := Equiv.subtypeEquivRight fun x => by simp [h]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup nd]

def mask (f : V → Bool) : List V → ℕ
  | [] => 0
  | x :: xs => Nat.bit (f x) (mask f xs)

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b => pop n b.div2 + if b.bodd then 1 else 0

lemma common (l : List V) (f g : V → Bool) :
    (l.filter fun z => f z && g z).length = pop l.length (mask f l &&& mask g l) := by
  rw [← List.countP_eq_length_filter]
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, ih, List.length_cons, mask, mask, Nat.land_bit, pop,
      Nat.div2_bit, Nat.bodd_bit]

def dot (x y : V) := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 +
  x 4*y 4 + x 5*y 5 + x 6*y 6 + x 7*y 7

def edge (x y : V) := dot x y == 4
def row (x : V) := mask (edge x) (slab 2)
def test (x y : V) : Bool :=
  (pop (slab 2).length (row x &&& row y) ==
    if dot x y == 8 then 27 else if dot x y == -4 then 0 else if edge x y then 16 else 10)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma counts : roots.length = 240 ∧ (slab 0).length = 126 ∧ (slab 2).length = 56 ∧
    (slab 0).all (fun a => ((slab 2).filter (edge a)).length == 12) = true ∧
    (slab 2).all (fun x => (slab 2).all (test x)) = true := by
  decide +kernel


lemma dot_sum (x y : V) : dot x y = ∑ i, x i * y i := by
  simp [dot, Fin.sum_univ_succ, add_assoc]

lemma dot_comm (x y : V) : dot x y = dot y x := by
  simp only [dot_sum, mul_comm]

lemma distance {x y : V} (hx : root x) (hy : root y) :
    (∑ i, (x - y) i ^ 2) = 16 - 2 * dot x y := by
  have e (i : Fin 8) : (x - y) i ^ 2 = x i ^ 2 + y i ^ 2 - 2 * (x i * y i) := by
    rw [Pi.sub_apply]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx.1, hy.1, dot_sum]
  norm_num

lemma diff {x y : V} (hx : root x) (hy : root y) :
    root (x - y) ↔ dot x y = 4 := by
  have h : lat (x - y) := by
    constructor
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      exact dvd_sub hx.2.1 hy.2.1
    · intro i j
      have := hx.2.2 i j
      have := hy.2.2 i j
      simp only [Pi.sub_apply]
      omega
  rw [root, distance hx hy, and_iff_left h]
  omega

lemma same {x y : V} (hx : root x) (hy : root y) :
    dot x y = 8 ↔ y = x := by
  constructor
  · intro e
    have h := distance hx hy
    rw [e] at h
    norm_num at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((x - y) i))).mp h
    funext i
    have hi := hz i (Finset.mem_univ _)
    exact (sub_eq_zero.mp (show x i - y i = 0 from sq_eq_zero_iff.mp hi)).symm
  · rintro rfl
    rw [dot_sum]
    simpa only [sq] using hx.1

lemma plus {x y : V} (hx : root x) (hy : root y) :
    root (x + y) ↔ dot x y = -4 := by
  have hn : root (-y) := by
    refine ⟨by simpa using hy.1, ?_, ?_⟩
    · simpa using hy.2.1
    · intro i j
      have := hy.2.2 i j
      simp only [Pi.neg_apply]
      omega
  rw [← sub_neg_eq_add, diff hx hn]
  simp only [dot_sum, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  omega

lemma top_dot {x : V} (hx : level 2 x) : dot top x = 4 := by
  have h := hx.2
  simp [dot, top]
  omega

lemma opp {x : V} (hx : level 2 x) : level 2 (top - x) := by
  have ht : root top := by
    refine ⟨?_, ?_, ?_⟩
    · norm_num [Fin.sum_univ_succ, top]
    · norm_num [Fin.sum_univ_succ, top]
    · intro i j
      have h (k : Fin 8) : top k % 2 = 0 := by fin_cases k <;> decide
      rw [h, h]
  refine ⟨(diff ht hx.1).mpr (top_dot hx), ?_⟩
  have := hx.2
  simp [top]
  omega

lemma opposite {x y : V} (hx : level 2 x) (hy : level 2 y) :
    dot x y = -4 ↔ y = top - x := by
  rw [← same (opp hx).1 hy.1]
  have e : dot (top - x) y = dot top y - dot x y := by
    simp only [dot_sum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [e, top_dot hy]
  omega

lemma adjacency {x y : V} (hx : level 2 x) (hy : level 2 y) :
    level 0 (x - y) ↔ dot x y = 4 := by
  have h := hx.2
  have g := hy.2
  rw [level, diff hx.1 hy.1, and_iff_left]
  simp only [Pi.sub_apply]
  omega

end Contact342

open Contact342

theorem Conjectures.Liuxiv.V1E8ContactRootGraph : (let V := Fin 8 → ℤ
let R := fun x : V => (∑ i, x i ^ 2) = 8 ∧ (4 : ℤ) ∣ ∑ i, x i ∧
  ∀ i j, x i % 2 = x j % 2
let θ : V := ![2,2,0,0,0,0,0,0]
let L := fun x : V => R x ∧ x 0 + x 1 = 0
let S := fun x : V => R x ∧ x 0 + x 1 = 2
let adj := fun x y : V => L (x - y)
Nat.card {x // R x} = 240 ∧ Nat.card {x // L x} = 126 ∧
Nat.card {x // S x} = 56 ∧
(∀ a, L a → Nat.card {x // S x ∧ S (x - a)} = 12) ∧
∀ x, S x → S (θ - x) ∧ θ - x ≠ x ∧
  ∀ y, S y → (R (x + y) ↔ y = θ - x) ∧
    Nat.card {z // S z ∧ adj x z ∧ adj y z} =
      if y = x then 27 else if y = θ - x then 0 else if adj x y then 16 else 10) := by
  intro V R θ L S adj
  obtain ⟨hr, hl, hs, ha, hb⟩ := counts
  have nd (k : ℤ) : (slab k).Nodup := roots_nd.filter _
  refine ⟨(card roots roots_nd R roots_mem).trans hr,
    (card (slab 0) (nd 0) L (slab_mem 0)).trans hl,
    (card (slab 2) (nd 2) S (slab_mem 2)).trans hs, ?_, ?_⟩
  · intro a h
    change level 0 a at h
    have e := beq_iff_eq.mp (List.all_eq_true.mp ha a ((slab_mem 0 a).mpr h))
    refine (card _ ((nd 2).filter (edge a)) (fun x => S x ∧ S (x-a)) ?_).trans e
    intro x
    rw [List.mem_filter, slab_mem]
    apply and_congr_right
    intro hx
    change (edge a x = true ↔ level 2 (x-a))
    rw [edge, beq_iff_eq, dot_comm, level, diff hx.1 h.1, and_iff_left]
    have := hx.2
    have := h.2
    change x 0 - a 0 + (x 1 - a 1) = 2
    omega
  · intro x hx
    change level 2 x at hx
    refine ⟨opp hx, ?_, ?_⟩
    · intro h
      have e := (opposite hx hx).mpr h.symm
      have g := (same hx.1 hx.1).mpr rfl
      omega
    intro y hy
    change level 2 y at hy
    refine ⟨(plus hx.1 hy.1).trans (opposite hx hy), ?_⟩
    have e := List.all_eq_true.mp (List.all_eq_true.mp hb x ((slab_mem 2 x).mpr hx))
      y ((slab_mem 2 y).mpr hy)
    have c := beq_iff_eq.mp e
    refine (card _ ((nd 2).filter fun z => edge x z && edge y z)
      (fun z => S z ∧ adj x z ∧ adj y z) ?_).trans ?_
    · intro z
      rw [List.mem_filter, slab_mem]
      apply and_congr_right
      intro hz
      change ((edge x z && edge y z) = true ↔ level 0 (x-z) ∧ level 0 (y-z))
      rw [Bool.and_eq_true, edge, edge, beq_iff_eq, beq_iff_eq, adjacency hx hz, adjacency hy hz]
    · rw [common]
      have hxy : dot x y = 4 ↔ adj x y := (adjacency hx hy).symm
      simpa only [row, edge, beq_iff_eq, same hx.1 hy.1, opposite hx hy, hxy, top, θ] using c
