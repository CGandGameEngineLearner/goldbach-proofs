import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
An elementary construction for the group and position lower bound.

Use n independent blocks of 2b positions. Each block activates one Boolean
face and one extra point on the other face. There are just 2b choices per
block. A finite product estimate controls every set of n or more positions.
This replaces the polynomial family in the task's construction outline.
-/

noncomputable section
namespace HM6Blocks
open Finset

abbrev Cell (b : ℕ) := Fin b × Bool
abbrev Pos (b n : ℕ) := Fin n × Cell b
abbrev Plan (b n : ℕ) := Fin n → Cell b
abbrev Slot (b n : ℕ) := Fin n × Option (Fin b)
abbrev Test (b n : ℕ) := Finset (Pos b n) × Pos b n
abbrev Line (b n : ℕ) := Plan b n × Finset (Slot b n)

variable {b n : ℕ}

def mark (z j : Cell b) : ℝ :=
  if j.1 = z.1 ∨ j.2 = z.2 then 1 else -1

lemma mark_total (j : Cell b) : (∑ z : Cell b, mark z j) = 2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin b, if j.1 = i then (2 : ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rcases j with ⟨u,v⟩
      by_cases hu : u = i
      · subst i
        simp [mark]
      · cases v <;> norm_num [mark, Fintype.sum_bool, hu]
    _ = _ := by simp

def points (g : Plan b n) (y : Slot b n) : Pos b n :=
  (y.1, match y.2 with
    | none => ((g y.1).1, !(g y.1).2)
    | some u => (u, (g y.1).2))

lemma active_covered (g : Plan b n) (x : Pos b n)
    (ha : x.2.1 = (g x.1).1 ∨ x.2.2 = (g x.1).2) :
    ∃ y : Slot b n, points g y = x := by
  rcases x with ⟨i,u,v⟩
  change u = (g i).1 ∨ v = (g i).2 at ha
  by_cases h : v = (g i).2
  · exact ⟨(i, some u), by simp [points, h]⟩
  · have e : (!(g i).2) = v := by
      cases v <;> cases he : (g i).2 <;> simp_all
    exact ⟨(i, none), by simp [points, e, ha.resolve_right h]⟩

def block (D : Finset (Pos b n)) (i : Fin n) : Finset (Cell b) :=
  univ.filter fun j => (i,j) ∈ D

lemma block_sum (D : Finset (Pos b n)) (f : Pos b n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ block D i, f (i,j)) = ∑ x ∈ D, f x := by
  calc
    _ = ∑ x : Pos b n, if x ∈ D then f x else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [block, sum_filter]
    _ = _ := by rw [← sum_filter]; simp

lemma block_mass (D : Finset (Pos b n)) :
    (∑ i : Fin n, ((block D i).card : ℝ)) = D.card := by
  simpa using block_sum D (fun _ => 1)

def partialScore (S : Finset (Cell b)) (z : Cell b) : ℝ :=
  ∑ j ∈ S, mark z j

def score (D : Finset (Pos b n)) (g : Plan b n) : ℝ :=
  ∑ x ∈ D, mark (g x.1) x.2

lemma score_blocks (D : Finset (Pos b n)) (g : Plan b n) :
    score D g = ∑ i, partialScore (block D i) (g i) :=
  (block_sum D fun x => mark (g x.1) x.2).symm

lemma partial_sum (S : Finset (Cell b)) :
    (∑ z, partialScore S z) = S.card * (2 : ℝ) := by
  unfold partialScore
  rw [sum_comm]
  simp [mark_total]

lemma partial_abs (S : Finset (Cell b)) (z : Cell b) :
    |partialScore S z| ≤ S.card := by
  calc
    _ ≤ ∑ j ∈ S, |mark z j| := abs_sum_le_sum_abs _ _
    _ = ∑ _j ∈ S, (1 : ℝ) := by
      refine sum_congr rfl fun j _ => ?_
      unfold mark
      split <;> norm_num
    _ = _ := by simp

/-- An exponential estimate using a quadratic remainder on the unit interval. -/
lemma one_block (S : Finset (Cell b)) (t c : ℝ) (ht : 0 < t)
    (hs : t * Fintype.card (Cell b) ≤ 1)
    (hc : c = t ^ 2 * Fintype.card (Cell b))
    (htc : (Fintype.card (Cell b) : ℝ) * c = t) :
    (∑ z, Real.exp (-t * partialScore S z)) ≤
      Fintype.card (Cell b) * Real.exp (-c * S.card) := by
  have hu : (S.card : ℝ) ≤ Fintype.card (Cell b) := by
    exact_mod_cast card_le_univ S
  have bound (z : Cell b) : Real.exp (-t * partialScore S z) ≤
      (1 + c * S.card) - t * partialScore S z := by
    have hp := partial_abs S z
    have hq : |-t * partialScore S z| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (hp.trans hu) ht.le).trans hs
    have h2 : partialScore S z ^ 2 ≤
        (Fintype.card (Cell b) : ℝ) * S.card := by
      rw [← sq_abs, sq]
      exact mul_le_mul (hp.trans hu) hp (abs_nonneg _) (by positivity)
    have h3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hq)).2
    rw [hc]
    nlinarith only [h3, mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]
  calc
    _ ≤ ∑ z, ((1 + c * S.card) - t * partialScore S z) :=
      sum_le_sum fun z _ => bound z
    _ = Fintype.card (Cell b) * (-c * S.card + 1) := by
      rw [sum_sub_distrib, ← mul_sum, partial_sum, sum_const, card_univ, nsmul_eq_mul]
      rw [← htc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

lemma moment (D : Finset (Pos b n)) (t c : ℝ) (ht : 0 < t)
    (hs : t * Fintype.card (Cell b) ≤ 1)
    (hc : c = t ^ 2 * Fintype.card (Cell b))
    (htc : (Fintype.card (Cell b) : ℝ) * c = t) :
    (∑ g : Plan b n, Real.exp (-t * score D g)) ≤
      Fintype.card (Plan b n) * Real.exp (-c * D.card) := by
  calc
    _ = ∑ g : Plan b n, ∏ i, Real.exp (-t * partialScore (block D i) (g i)) := by
      refine sum_congr rfl fun g _ => ?_
      rw [score_blocks, mul_sum, Real.exp_sum]
    _ = ∏ i, ∑ z : Cell b, Real.exp (-t * partialScore (block D i) z) :=
      (Fintype.prod_sum (κ := fun _ : Fin n => Cell b)
        (fun i z => Real.exp (-t * partialScore (block D i) z))).symm
    _ ≤ ∏ i, (Fintype.card (Cell b) : ℝ) * Real.exp (-c * (block D i).card) := by
      apply prod_le_prod₀
      · exact fun i _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      · exact fun i _ => one_block (block D i) t c ht hs hc htc
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum, block_mass]
      simp [Plan]

def Bad (D : Finset (Pos b n)) (g : Plan b n) : Prop :=
  n ≤ D.card ∧ score D g ≤ 0

open scoped Classical in
def charge (D : Finset (Pos b n)) (g : Plan b n) : ℝ :=
  if Bad D g then 1 else 0

lemma charge_nonneg (D : Finset (Pos b n)) (g : Plan b n) : 0 ≤ charge D g := by
  unfold charge
  split <;> norm_num

lemma free_plan (K : Finset (Test b n)) (hb : 0 < b)
    (t c : ℝ) (ht : 0 < t) (hpos : 0 < c)
    (hs : t * Fintype.card (Cell b) ≤ 1)
    (hc : c = t ^ 2 * Fintype.card (Cell b))
    (htc : (Fintype.card (Cell b) : ℝ) * c = t)
    (hK : (K.card : ℝ) < Real.exp (c * n)) :
    ∃ g : Plan b n, ∀ x ∈ K, ¬ Bad x.1 g := by
  classical
  have hG : (0 : ℝ) < Fintype.card (Plan b n) := by
    simp only [Plan, Cell, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    positivity
  have cost (D : Finset (Pos b n)) : (∑ g, charge D g) ≤
      (Fintype.card (Plan b n) : ℝ) * Real.exp (-(c * n)) := by
    by_cases hd : n ≤ D.card
    · calc
        _ ≤ ∑ g, Real.exp (-t * score D g) := by
          refine sum_le_sum fun g _ => ?_
          unfold charge
          split
          · next h =>
              exact Real.one_le_exp_iff.mpr
                (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) h.2)
          · exact (Real.exp_pos _).le
        _ ≤ _ := (moment D t c ht hs hc htc).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by
            rw [neg_mul]
            exact neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hpos.le))) hG.le)
    · have hz (g : Plan b n) : charge D g = 0 := by simp [charge, Bad, hd]
      rw [sum_eq_zero (fun g _ => hz g)]
      exact mul_nonneg hG.le (Real.exp_pos _).le
  by_contra! h
  have cover (g : Plan b n) : 1 ≤ ∑ x ∈ K, charge x.1 g := by
    obtain ⟨x, hx, hbad⟩ := h g
    calc
      (1 : ℝ) = charge x.1 g := by simp [charge, hbad]
      _ ≤ _ := single_le_sum (f := fun y : Test b n => charge y.1 g)
        (fun y _ => charge_nonneg y.1 g) hx
  apply lt_irrefl (Fintype.card (Plan b n) : ℝ)
  calc
    _ = ∑ _g : Plan b n, (1 : ℝ) := by simp
    _ ≤ ∑ g : Plan b n, ∑ x ∈ K, charge x.1 g := sum_le_sum fun g _ => cover g
    _ = ∑ x ∈ K, ∑ g, charge x.1 g := sum_comm
    _ ≤ ∑ _x ∈ K, (Fintype.card (Plan b n) : ℝ) * Real.exp (-(c * n)) :=
      sum_le_sum fun x _ => cost x.1
    _ = Fintype.card (Plan b n) * ((K.card : ℝ) / Real.exp (c * n)) := by
      rw [sum_const, nsmul_eq_mul, Real.exp_neg, div_eq_mul_inv]
      ring
    _ < _ := by
      have hr := (div_lt_one (Real.exp_pos (c * n))).mpr hK
      exact (mul_lt_mul_of_pos_left hr hG).trans_eq (mul_one _)

/-- Fewer omitted slots always gives a strictly earlier line. -/
def missing (r : Line b n) : ℕ := Fintype.card (Slot b n) - r.2.card

def code (r : Line b n) : ℕ :=
  missing r * Fintype.card (Line b n) + (Fintype.equivFin (Line b n) r).val

lemma code_lt {r s : Line b n} (h : missing r < missing s) : code r < code s := by
  calc
    code r < (missing r + 1) * Fintype.card (Line b n) := by
      rw [add_mul, one_mul]
      exact Nat.add_lt_add_left (Fintype.equivFin (Line b n) r).isLt _
    _ ≤ missing s * Fintype.card (Line b n) := Nat.mul_le_mul_right _ h
    _ ≤ code s := Nat.le_add_right _ _

lemma code_inj : Function.Injective (code (b := b) (n := n)) := by
  intro r s h
  have he : missing r = missing s :=
    le_antisymm (le_of_not_gt (fun h' => (ne_of_lt (code_lt h')) h.symm))
      (le_of_not_gt (fun h' => (ne_of_lt (code_lt h')) h))
  unfold code at h
  rw [he] at h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

def lastCode (b n : ℕ) : ℕ := (univ : Finset (Line b n)).sup code + 1
def rows (b n : ℕ) : Finset ℕ :=
  insert (lastCode b n) ((univ : Finset (Line b n)).image code)

lemma lt_last (r : Line b n) : code r < lastCode b n :=
  Nat.lt_succ_of_le (Finset.le_sup (f := code) (mem_univ r))

lemma row_mem (r : Line b n) : code r ∈ rows b n :=
  mem_insert_of_mem (mem_image_of_mem code (mem_univ r))

lemma rows_count (b n : ℕ) :
    (rows b n).card = (b * 2) ^ n * 2 ^ (n * (b + 1)) + 1 := by
  have h : lastCode b n ∉ (univ : Finset (Line b n)).image code := by
    intro he
    obtain ⟨r, _, e⟩ := mem_image.mp he
    exact (lt_last r).ne e
  unfold rows
  rw [card_insert_of_notMem h, card_image_of_injective _ code_inj, card_univ]
  simp [Line, Slot, Plan, Cell, Fintype.card_prod,
    Fintype.card_finset, Fintype.card_option]

def Hit (r : Line b n) (x : Test b n) : Prop :=
  Bad x.1 r.1 ∨ ∃ y ∈ r.2, points r.1 y = x.2

open scoped Classical in
def errors (b n : ℕ) (q : ℕ) : Finset (Test b n) :=
  univ.filter fun x => ∃ r : Line b n, code r = q ∧ Hit r x

lemma error_code (r : Line b n) (x : Test b n) :
    x ∈ errors b n (code r) ↔ Hit r x := by
  classical
  simp only [errors, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact code_inj hs ▸ hx
  · exact fun hx => ⟨r,rfl,hx⟩

lemma last_empty (b n : ℕ) : errors b n (lastCode b n) = ∅ := by
  classical
  ext x
  simp only [errors, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨r,h,_⟩
  exact (lt_last r).ne h

def unused (K : Finset (Test b n)) : Finset (Pos b n) :=
  univ \ K.image Prod.snd

lemma unused_card (K : Finset (Test b n)) (hb : 0 < b)
    (hK : K.card < (b * 2 - 1) * n) : n ≤ (unused K).card := by
  have h := card_image_le (s := K) (f := Prod.snd)
  have he : n * (b * 2) = (b * 2 - 1) * n + n := by
    rw [mul_comm n, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ b * 2)]
  unfold unused
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  simp only [Pos, Cell, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

def Reads (U : Finset (Test b n)) (q : ℕ) : Prop :=
  q ∈ rows b n ∧ Disjoint U (errors b n q) ∧
  ∀ j ∈ rows b n, j < q → ¬ Disjoint U (errors b n j)

/-- No message in K can reach the final, perfect row. -/
lemma read_line (K U : Finset (Test b n)) (hU : U ⊆ K) (q : ℕ)
    (hr : Reads U q) (hf : ∃ g : Plan b n, ∀ x ∈ K, ¬ Bad x.1 g) :
    ∃ r : Line b n, code r = q := by
  rcases mem_insert.mp hr.1 with hq | hq
  · obtain ⟨g,hg⟩ := hf
    let r : Line b n := (g,∅)
    exfalso
    apply hr.2.2 (code r) (row_mem r) (by rw [hq]; exact lt_last r)
    apply disjoint_left.mpr
    intro x hx he
    rcases (error_code r x).mp he with hb | ⟨y, hy, _⟩
    · exact hg x (hU hx) hb
    · exact (notMem_empty y) hy
  · obtain ⟨r,_,e⟩ := mem_image.mp hq
    exact ⟨r,e⟩

/-- A readable line must include every active, unused position. -/
lemma forced (K U : Finset (Test b n)) (hU : U ⊆ K) (r : Line b n)
    (hr : Reads U (code r)) (j : Pos b n) (hj : j ∈ unused K)
    (y : Slot b n) (hy : points r.1 y = j) : y ∈ r.2 := by
  by_contra hn
  let s : Line b n := (r.1,insert y r.2)
  have hs : code s < code r := by
    apply code_lt
    have h := card_le_univ (insert y r.2)
    rw [card_insert_of_notMem hn] at h
    simp only [missing, s, card_insert_of_notMem hn]
    omega
  apply hr.2.2 (code s) (row_mem s) hs
  apply disjoint_left.mpr
  intro x hx he
  apply disjoint_left.mp hr.2.1 hx
  apply (error_code r x).mpr
  rcases (error_code s x).mp he with hbad | ⟨y',hy',e⟩
  · exact Or.inl hbad
  rcases mem_insert.mp hy' with h | h
  · subst y'
    have h' : x.2 = j := e.symm.trans hy
    exact False.elim ((mem_sdiff.mp hj).2 (mem_image.mpr ⟨x,hU hx,h'⟩))
  · exact Or.inr ⟨y',h,e⟩

def sign (q : ℕ) (x : Test b n) : ℝ :=
  if x ∈ errors b n q then 1 else -1

lemma excess (K U : Finset (Test b n)) (hU : U ⊆ K) (q : ℕ)
    (hr : Reads U q) (hf : ∃ g : Plan b n, ∀ x ∈ K, ¬ Bad x.1 g)
    (hn : 0 < n) (hD : n ≤ (unused K).card) :
    0 < ∑ j ∈ unused K, sign q (unused K,j) := by
  obtain ⟨r, rfl⟩ := read_line K U hU q hr hf
  by_cases h : Bad (unused K) r.1
  · have hh (j : Pos b n) : sign (code r) (unused K,j) = 1 := by
      exact ite_eq_left ((error_code _ _).mpr (Or.inl h))
    simp only [hh, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hn.trans_le hD
  · have hs : 0 < score (unused K) r.1 :=
      lt_of_not_ge (fun he => h ⟨hD,he⟩)
    apply lt_of_lt_of_le hs
    refine sum_le_sum fun j hj => ?_
    unfold mark
    split
    · rename_i ha
      obtain ⟨y,hy⟩ := active_covered r.1 j ha
      have hm := forced K U hU r hr j hj y hy
      have hh : (unused K,j) ∈ errors b n (code r) :=
        (error_code _ _).mpr (Or.inr ⟨y,hm,hy⟩)
      simp [sign, hh]
    · unfold sign
      split <;> norm_num

/-- The common list indexed by unused positions separates every mixed vote. -/
lemma no_mix (K : Finset (Test b n)) (hn : 0 < n) (hD : n ≤ (unused K).card)
    (hf : ∃ g : Plan b n, ∀ x ∈ K, ¬ Bad x.1 g)
    {I : Type} [Fintype I] (w : I → ℝ) (U : I → Finset (Test b n)) (q : I → ℕ)
    (hr : ∀ i, U i ⊆ K ∧ Reads (U i) (q i)) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1)
    (he : ∀ x : Test b n, (∑ i, if x ∈ errors b n (q i) then w i else 0) ≤ 1 / 2) :
    False := by
  have he' (x : Test b n) : ∑ i, w i * sign (q i) x ≤ 0 := by
    calc
      _ = ∑ i, (2 * (if x ∈ errors b n (q i) then w i else 0) - w i) := by
        refine sum_congr rfl fun i _ => ?_
        unfold sign
        split <;> ring
      _ ≤ 0 := by
        rw [sum_sub_distrib, ← mul_sum, hs]
        linarith [he x]
  have pos (i : I) : 0 < ∑ j ∈ unused K, sign (q i) (unused K,j) :=
    excess K (U i) (hr i).1 (q i) (hr i).2 hf hn hD
  have hw' : ∃ i, 0 < w i := by
    by_contra! hh
    have h0 : ∑ i, w i ≤ 0 := sum_nonpos fun i _ => hh i
    linarith
  obtain ⟨u,hu⟩ := hw'
  have hp : 0 < ∑ i, w i * ∑ j ∈ unused K, sign (q i) (unused K,j) :=
    sum_pos' (fun i _ => mul_nonneg (hw i) (pos i).le)
      ⟨u,mem_univ _,mul_pos hu (pos u)⟩
  simp only [mul_sum] at hp
  rw [sum_comm] at hp
  exact (not_lt_of_ge (sum_nonpos (fun j _ => he' (unused K,j)))) hp

lemma large_blocks (B c : ℝ) (N : ℕ) (hc : 0 < c) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ B * n < Real.exp (c * n) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * B / c ^ 2)
  let n := m + N + 1
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by dsimp [n]; omega : 0 < n)
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast (by dsimp [n]; omega : m ≤ n)
  have hbound := (div_lt_iff₀ (sq_pos_of_pos hc)).mp (hm.trans_le hm')
  refine ⟨n, by dsimp [n]; omega, by dsimp [n]; omega, ?_⟩
  calc
    _ < (c * n / 2) ^ 2 := by
      nlinarith only [mul_lt_mul_of_pos_right hbound hn]
    _ ≤ (Real.exp (c * n / 2)) ^ 2 := by
      have hle : c * n / 2 ≤ Real.exp (c * n / 2) := by
        linarith [Real.add_one_le_exp (c * n / 2)]
      exact pow_le_pow_left₀ (by positivity) hle 2
    _ = _ := by rw [sq, ← Real.exp_add, add_halves]

lemma parameters (a : ℕ) (ha : 1 ≤ a) :
    ∃ b d : ℕ, 0 < b ∧ b * 2 ≤ 2 ^ d ∧ (d+b+2) * (2*a-1) < a * (b*2-1) := by
  let u := 8*a+8
  let b := u^2
  let d := u*2+1
  have hb : 0 < b := by dsimp [b,u]; positivity
  refine ⟨b,d,hb,?_,?_⟩
  · have h : u < 2^u := Nat.lt_pow_self (by decide)
    dsimp [d,b]
    rw [pow_succ 2 (u*2), pow_mul 2 u 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le _)
  · have h1 : (d+b+2) * (2*a-1) + (d+b+2) = (d+b+2) * (2*a) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*a)]
    have h2 : a * (b*2-1) + a = a * (b*2) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b*2)]
    have h3 : (d+b+2) * (2*a) + a < a * (b*2) + (d+b+2) := by
      dsimp [d,b,u]
      nlinarith
    omega

lemma size_lower (hb : 0 < b) (n : ℕ) : n < (rows b n).card := by
  rw [rows_count]
  have hl : 0 < (b * 2)^n := by positivity
  have hu : n ≤ n * (b + 1) := by rw [mul_add, mul_one]; omega
  have ho : n < 2 ^ n := Nat.lt_pow_self (by decide)
  have hx := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have hbig := Nat.mul_le_mul_right (2 ^ (n * (b+1))) (show 1 ≤ (b*2)^n from hl)
  rw [one_mul] at hbig
  omega

lemma size_upper (a d : ℕ) (hn : 0 < n) (hd : b * 2 ≤ 2 ^ d)
    (he : (d+b+2) * (2*a-1) < a * (b*2-1)) :
    (rows b n).card ^ (2*a-1) < 2 ^ (a * ((b*2-1) * n)) := by
  have hu : (rows b n).card ≤ 2 ^ ((d+b+2)*n) := by
    rw [rows_count]
    calc
      _ ≤ (2 ^ d)^n * 2^(n * (b+1)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)) _
      _ = 2 ^ (d*n+n*(b+1)) + 1 := by rw [pow_add, pow_mul 2 d n]
      _ ≤ 2 ^ (d*n+n*(b+1)+1) := by
        rw [pow_succ]
        have hp : 0 < 2 ^ (d*n+n*(b+1)) := by positivity
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  calc
    _ ≤ (2 ^ ((d+b+2)*n)) ^ (2*a-1) := Nat.pow_le_pow_left hu _
    _ = 2 ^ ((d+b+2)*(2*a-1)*n) := by rw [← pow_mul]; congr 1; ring
    _ < _ := by
      rw [← mul_assoc a]
      exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right he hn)

lemma choose_n (b N : ℕ) (hb : 0 < b) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
      ∀ K : Finset (Test b n), K.card < (b*2-1)*n →
        ∃ g : Plan b n, ∀ x ∈ K, ¬ Bad x.1 g := by
  let B : ℝ := Fintype.card (Cell b)
  have he : B = ((b * 2 : ℕ) : ℝ) := by simp [B, Cell]
  have hB : 1 ≤ B := by
    rw [he]
    exact_mod_cast (by omega : 1 ≤ b*2)
  have hpos : 0 < B := by linarith
  let t : ℝ := 1 / B ^ 2
  let c : ℝ := t ^ 2 * B
  have ht : 0 < t := by dsimp [t]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : t * B ≤ 1 := by
    dsimp [t]
    field_simp
    nlinarith
  have hcal : B * c = t := by dsimp [c,t]; field_simp
  obtain ⟨n,hN,hn,hexp⟩ := large_blocks B c N hc
  refine ⟨n,hN,hn,fun K hK => free_plan K hb t c ht hc hs rfl hcal ?_⟩
  apply lt_trans _ hexp
  rw [he]
  exact_mod_cast hK.trans_le (Nat.mul_le_mul_right n (Nat.sub_le _ _))

end HM6Blocks
open HM6Blocks

theorem Conjectures.SampleCompression.GroupPositionLowerBound : (by
  classical
  let valid (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) :=
    ∃ z ∈ R, E z = ∅
  let read (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (U : Finset X) (i : ℕ) :=
    i ∈ R ∧ Disjoint U (E i) ∧ ∀ j ∈ R, j < i → ¬ Disjoint U (E j)
  let win (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (K : Finset X) (strict : Bool) :=
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, let e := ∑ i, if x ∈ E (r i) then w i else 0
               if strict then e < 1/2 else e ≤ 1/2
  let hard (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (k : ℕ) :=
    ∀ K : Finset X, K.card < k → ¬ win X R E K false
  exact ∀ a N : ℕ, 1 ≤ a →
    ∃ (X : Type) (_ : Fintype X) (R : Finset ℕ) (E : ℕ → Finset X) (k : ℕ),
      valid X R E ∧ 2 ≤ R.card ∧ N ≤ R.card ∧
      R.card^(2*a-1) < 2^(a*k) ∧ hard X R E k) := by
  classical
  intro valid read win hard a N ha
  obtain ⟨b,d,hb,hd,he⟩ := parameters a ha
  obtain ⟨n,hN,hn,hfree⟩ := choose_n b N hb
  have hl := size_lower hb n
  refine ⟨Test b n, inferInstance, rows b n, errors b n, (b*2-1)*n,
    ⟨lastCode b n, Finset.mem_insert_self _ _, last_empty b n⟩, by omega, by omega,
    size_upper a d hn hd he, ?_⟩
  intro K hK hwin
  obtain ⟨I,hI,w,U,q,hr,hw,hs,hbound⟩ := hwin
  apply no_mix K hn (unused_card K hb hK) (hfree K hK) w U q hr hw hs
  intro x
  have hx := hbound x
  simp at hx ⊢
  refine le_trans (Finset.sum_le_sum ?_) hx
  intro i _
  by_cases hy : x ∈ errors b n (q i) <;> simp [hy]

end
