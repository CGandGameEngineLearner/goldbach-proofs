import Mathlib
import Conjectures.ArxivProblems.RectangularCyclicRank.Filtration

/-!
# Cyclic diagrams

Build a module over the given field, using a finite set of cells as basis.
Wrapping in one direction raises the index in the other. Estimate the
rank seen in the rectangle by the surviving visible cells.
-/

/-! Nilpotent examples from finite diagrams of exponents. -/

noncomputable section
namespace RectangularRank

open Polynomial Finset Module

variable {K : Type*} [Field K]

/-- Sections of a staircase. Passage through the right edge adds b to
the second exponent. The last condition makes this well-defined on zeros. -/
structure Board (a b : ℕ) where
  height : ℕ → ℕ
  first : 0 < a
  second : 0 < b
  bound : ∀ i < a, height i ≤ 2*b
  down : ∀ i, i+1 < a → height (i+1) ≤ height i
  wrap : ∀ i, i+1 = a → height 0 ≤ height i + b

namespace Board

variable {a b : ℕ} (d : Board a b)

def cells : Finset (ℕ × ℕ) :=
  (range a).biUnion fun i => {i} ×ˢ range (d.height i)

@[simp] theorem cell {i j : ℕ} :
    (i,j) ∈ d.cells ↔ i < a ∧ j < d.height i := by
  simp [cells, mem_biUnion]

theorem count : d.cells.card = ∑ i ∈ range a, d.height i := by
  unfold cells
  rw [card_biUnion]
  · simp
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro v hv hv'
  simp only [mem_product, mem_singleton] at hv hv'
  exact hij (hv.1.symm.trans hv'.1)

variable (K : Type*) [Field K]

abbrev Space := ↥d.cells → K

theorem dimension : finrank K (d.Space K) = d.cells.card := by
  simp [Space]

def basis : Basis (↥d.cells) K (d.Space K) := Pi.basisFun K _

/-- The basis vector of a cell, extended by zero off the diagram. -/
def atom (i j : ℕ) : d.Space K :=
  if h : (i,j) ∈ d.cells then d.basis K ⟨(i,j),h⟩ else 0

theorem blank {i j : ℕ} (h : d.height i ≤ j) : d.atom K i j = 0 := by
  simp [atom, Nat.not_lt.mpr h]

def word (i j : ℕ) : d.Space K := d.atom K (i % a) (j+i/a*b)

theorem word_lt {i : ℕ} (hi : i < a) (j : ℕ) : d.word K i j = d.atom K i j := by
  simp [word, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]

theorem word_add (i j : ℕ) :
    d.word K (i+a) j = d.word K i (j+b) := by
  rw [word, word, Nat.add_div_right _ d.first, Nat.add_mod_right, Nat.add_mul, one_mul]
  congr 1
  omega

theorem word_a (j : ℕ) : d.word K a j = d.atom K 0 (j+b) := by
  simpa only [zero_add, d.word_lt K d.first] using d.word_add K 0 j

theorem high {j : ℕ} (hj : 2*b ≤ j) (i : ℕ) : d.word K i j = 0 := by
  exact d.blank K ((d.bound _ (Nat.mod_lt i d.first)).trans (by omega))

theorem far {i : ℕ} (hi : 2*a ≤ i) (j : ℕ) : d.word K i j = 0 := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hi
  rw [show i = q+a+a by omega, word_add, word_add]
  exact d.high K (by omega) _

def step₁ : d.Space K →ₗ[K] d.Space K :=
  (d.basis K).constr K fun c => d.word K (c.val.1+1) c.val.2

def step₂ : d.Space K →ₗ[K] d.Space K :=
  (d.basis K).constr K fun c => d.atom K c.val.1 (c.val.2+1)

theorem step₁_lt {i : ℕ} (hi : i < a) (j : ℕ) :
    d.step₁ K (d.word K i j) = d.word K (i+1) j := by
  rw [d.word_lt K hi]
  by_cases hj : j < d.height i
  · rw [atom,dite_eq_left (d.cell.mpr ⟨hi,hj⟩),step₁,Basis.constr_basis]
  rw [d.blank K (le_of_not_gt hj), map_zero]
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ a from hi) with he|he
  · rw [he, word_a, d.blank K ((d.wrap i he).trans (by omega))]
  rw [d.word_lt K he, d.blank K ((d.down i he).trans (by omega))]

theorem shift₁ (i j : ℕ) : d.step₁ K (d.word K i j) = d.word K (i+1) j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    rcases lt_or_ge i a with h|h
    · exact d.step₁_lt K h j
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le h
    rw [show i = q+a by omega, d.word_add, ih q (by have := d.first; omega),
      show q+a+1 = q+1+a by omega, d.word_add]

theorem shift₂ (i j : ℕ) : d.step₂ K (d.word K i j) = d.word K i (j+1) := by
  have aux (r n : ℕ) (hr : r < a) :
      d.step₂ K (d.atom K r n) = d.atom K r (n+1) := by
    by_cases hn : n < d.height r
    · rw [atom,dite_eq_left (d.cell.mpr ⟨hr,hn⟩),step₂,Basis.constr_basis]
    rw [d.blank K (le_of_not_gt hn),map_zero,d.blank K (by omega)]
  rw [word, word, aux _ _ (Nat.mod_lt _ d.first)]
  congr 1
  omega

theorem spans :
    Submodule.span K {v | ∃ i j, j ≤ b ∧ d.word K i j = v} = ⊤ := by
  apply top_unique
  rw [← (d.basis K).span_eq, Submodule.span_le]
  rintro _ ⟨⟨⟨i,j⟩,h⟩,rfl⟩
  obtain ⟨hi,hj⟩ := d.cell.mp h
  have e : d.atom K i j = d.basis K ⟨_,h⟩ := dite_eq_left h
  apply Submodule.subset_span
  by_cases hj' : j ≤ b
  · exact ⟨i,j,hj', (d.word_lt K hi _).trans e⟩
  have := d.bound _ hi
  refine ⟨i+a, j-b, by omega, ?_⟩
  rw [word_add, Nat.sub_add_cancel (by omega), d.word_lt K hi, e]

theorem free : FreeAt (edge K (d.word K) a b) b := by
  have h₀ : (1:K[X]) ∈ edge K (d.word K) a b := by
    rw [edge_iff]
    refine ⟨by simp, ?_⟩
    rw [← pow_zero (X : K[X]), row_power (Nat.zero_le b), word_a, zero_add,
      ← d.word_lt K d.first]
    exact in_rect d.first le_rfl
  have hb : (X:K[X])^b ∈ edge K (d.word K) a b := by
    rw [edge_iff, natDegree_X_pow, row_power le_rfl, word_a, d.blank K
      ((d.bound _ d.first).trans (by omega))]
    exact ⟨le_rfl,Submodule.zero_mem _⟩
  exact ⟨⟨_,hb,pow_ne_zero _ X_ne_zero,natDegree_X_pow b⟩,
    fun g hg => isUnit_of_dvd_one (hg _ h₀)⟩

end Board

end RectangularRank

end

/-! Dimensions of the examples and the unseen coordinates. -/

noncomputable section
namespace RectangularRank

open Polynomial Finset Module

variable {K : Type*} [Field K]

namespace Board

variable {a b : ℕ} (d : Board a b)

/-- A cell to the right of column zero and above degree b is outside
the initial rectangle, even after the identification on the last column. -/
theorem missed (K : Type*) [Field K] {T : Finset (ℕ × ℕ)} (sub : T ⊆ d.cells)
    (skip : ∀ p ∈ T, 0 < p.1 ∧ b < p.2) :
    finrank K (rect K (d.word K) (a+1) b) + T.card ≤ d.cells.card := by
  let r := d.cells \ T
  let v : ↥r → d.Space K := fun x => d.atom K x.val.1 x.val.2
  have inside {i j : ℕ} (out : (i,j) ∉ T) :
      d.atom K i j ∈ Submodule.span K (Set.range v) := by
    by_cases h : (i,j) ∈ d.cells
    · exact Submodule.subset_span ⟨⟨_,mem_sdiff.mpr ⟨h,out⟩⟩,rfl⟩
    rw [atom,dite_eq_right h]
    exact Submodule.zero_mem _
  have le : rect K (d.word K) (a+1) b ≤ Submodule.span K (Set.range v) := by
    apply rect_le.mpr
    intro i j hi hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · rw [word_a]
      exact inside fun e => (lt_irrefl 0) (skip _ e).1
    rw [word_lt _ _ h]
    exact inside fun e => (not_lt_of_ge hj) (skip _ e).2
  have bound := (Submodule.finrank_mono le).trans (finrank_range_le_card v)
  rw [Fintype.card_coe] at bound
  exact (Nat.add_le_add_right bound _).trans_eq (card_sdiff_add_card_eq_card sub)

def small (ha : 0 < a) (hb : 0 < b) (R : ℕ) : Board a b where
  height i := min R ((i+1)*b) - min R (i*b)
  first := ha
  second := hb
  bound := by intro i _; rw [Nat.succ_mul]; omega
  down := by intro i _; simp only [Nat.succ_mul]; omega
  wrap := by intro i _; simp only [zero_add,one_mul,zero_mul]; omega

theorem small_count (ha : 0 < a) (hb : 0 < b) (R : ℕ) (hr : R ≤ a*b) :
    (small ha hb R).cells.card = R := by
  have step (m : ℕ) : ∑ i ∈ range m, (small ha hb R).height i = min R (m*b) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      change _ + (min R ((m+1)*b) - min R (m*b)) = _
      rw [Nat.succ_mul]
      omega
  rw [count, step, min_eq_left hr]

/-- The initial block has length a-v+1. The following column holds a
possible remainder of h cells. -/
def shape (a b u v h i : ℕ) : ℕ :=
  (b-u+1) + (if i < a-v+1 then b else 0) + (if i = a-v+1 then h else 0)

def large (ha : 0 < a) (hb : 0 < b) {u h : ℕ}
    (hl : h < u) (hu' : u ≤ b) (v : ℕ) : Board a b where
  height := shape a b u v h
  first := ha
  second := hb
  bound := by intro i _; unfold shape; split_ifs <;> omega
  down := by intro i _; unfold shape; split_ifs <;> omega
  wrap := by
    intro i _
    unfold shape
    rw [ite_eq_left (Nat.zero_lt_succ _), ite_eq_right (Nat.zero_ne_add_one _)]
    omega

theorem shape_count {u v h : ℕ} (hv : 0 < v) (hv' : v ≤ a) (one : v = 1 → h = 0) :
    ∑ i ∈ range a, shape a b u v h i = a*(b-u+1)+(a-v+1)*b+h := by
  have prefix_count :
      (∑ i ∈ range a, if i < a-v+1 then b else 0) = (a-v+1)*b := by
    rw [← sum_filter]
    have eq : (range a).filter (fun i => i < a-v+1) = range (a-v+1) := by
      ext x
      simp only [mem_filter, mem_range]
      omega
    rw [eq,sum_const,card_range,smul_eq_mul]
  have tail_count : (∑ i ∈ range a, if i = a-v+1 then h else 0) = h := by
    by_cases hv₁ : v = 1
    · simp [one hv₁]
    simp [show a-v+1 < a by omega]
  unfold shape
  rw [sum_add_distrib,sum_add_distrib,prefix_count,tail_count,sum_const,card_range,
    smul_eq_mul]

end Board

namespace Board

variable {a b u v h : ℕ}

theorem large_missed (ha : 0 < a) (hb : 0 < b) (hl : h < u) (hu : u ≤ b)
    (hv : 0 < v) (hv' : v ≤ a) (K : Type*) [Field K] :
    let d := large ha hb hl hu v
    finrank K (rect K (d.word K) (a+1) b) + (b-u)*(a-v) ≤ d.cells.card := by
  intro d
  let T := Icc 1 (a-v) ×ˢ Ico (b+1) (b-u+1+b)
  have sub : T ⊆ d.cells := by
    rintro ⟨i,j⟩ hp
    rw [cell]
    simp only [T,mem_product,mem_Icc,mem_Ico] at hp
    change i < a ∧ j < shape a b u v h i
    unfold shape
    split_ifs <;> omega
  have sk : ∀ p ∈ T, 0 < p.1 ∧ b < p.2 := by
    rintro ⟨i,j⟩ hp
    simp only [T,mem_product,mem_Icc,mem_Ico] at hp
    exact ⟨hp.1.1,hp.2.1⟩
  have countT : T.card = (b-u)*(a-v) := by
    unfold T
    rw [card_product, Nat.card_Icc, Nat.card_Ico,mul_comm]
    congr 1; omega
  rw [← countT]
  exact d.missed K sub sk

theorem shape_area (ha : 0 < a) (hb : 0 < b) (hl : h < u) (hu : u ≤ b)
    (hv : 0 < v) (hv' : v ≤ a) (one : v = 1 → h = 0) {k : ℕ} (hk : h+k = u*v+1) :
    (large ha hb hl hu v).cells.card + k = (a+1)*(b+1)+(b-u)*(a-v) := by
  rw [Board.count]
  change (∑ i ∈ range a, shape a b u v h i) + k = _
  rw [shape_count hv hv' one]
  have e : (b-u)+u = b := Nat.sub_add_cancel hu
  have q : (a-v)+v = a := Nat.sub_add_cancel hv'
  nlinarith only [hk, congrArg (fun x => a*x) e, congrArg (fun x => b*x) q,
    congrArg (fun x => v*x) e, congrArg (fun x => (b-u)*x) q]

end Board

end RectangularRank

end
