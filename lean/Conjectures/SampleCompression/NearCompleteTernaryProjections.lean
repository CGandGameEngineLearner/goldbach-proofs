import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Field
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sups
import Mathlib.Data.Fintype.Basic

/- A finite cubical parity argument and compactness give a simultaneous zero.
   This supplies the weights for randomized selection. A signed average
   bounds the loss, and a finite family of distinguishing coordinates
   gives the required set of anchors. -/

section
open Finset

namespace Anchors.Cube

variable {X : Type} [DecidableEq X]

abbrev Z := ZMod 2
abbrev Pt (X : Type) := X → ℕ
abbrev Chain (X : Type) := Pt X → Finset X → Z

def nxt (x : Pt X) (i : X) : Pt X := fun j => x j + if i = j then 1 else 0

private theorem nxt_comm (x : Pt X) (i j : X) :
    nxt (nxt x i) j = nxt (nxt x j) i := by
  funext k
  exact Nat.add_right_comm _ _ _

def d (c : Chain X) : Chain X := fun x s =>
  ∑ i ∈ s, (c (nxt x i) (s.erase i) - c x (s.erase i))

private theorem dd (c : Chain X) (x : Pt X) (s : Finset X) : d (d c) x s = 0 := by
  let F (i j : X) := (c (nxt (nxt x i) j) ((s.erase i).erase j)
    - c (nxt x i) ((s.erase i).erase j)) -
    (c (nxt x j) ((s.erase i).erase j) - c x ((s.erase i).erase j))
  have hF (i j : X) : F i j = F j i := by
    unfold F
    rw [nxt_comm x i j, erase_right_comm (a := i) (b := j)]
    exact sub_sub_sub_comm ..
  have hx : d (d c) x s =
      ∑ p ∈ s.sigma (fun i => s.erase i), F p.1 p.2 := by
    rw [sum_sigma]
    simp only [d, F, sum_sub_distrib]
  rw [hx]
  refine sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · intro p _
    change F p.1 p.2 + F p.2 p.1 = 0
    rw [hF p.1 p.2, ← two_mul, show (2 : Z) = 0 by decide, zero_mul]
  · rintro ⟨i,j⟩ h _
    exact fun e => (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_sigma.mp h
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj,mem_erase.mpr ⟨hne.symm,hi⟩⟩
  · intro p _
    rfl

def Cell (x : Pt X) (s : Finset X) (y : Pt X) : Prop :=
  ∀ j, x j ≤ y j ∧ y j ≤ x j + if j ∈ s then 1 else 0

private theorem inside (x : Pt X) (s : Finset X) : Cell x s x := by
  intro j
  exact ⟨le_rfl, Nat.le_add_right ..⟩

private theorem sides {x y : Pt X} {s : Finset X} {i : X} (hi : i ∈ s)
    (h : Cell x (s.erase i) y ∨ Cell (nxt x i) (s.erase i) y) : Cell x s y := by
  intro j
  by_cases e : i = j
  · subst j
    rcases h with h|h <;> specialize h i <;> simp [nxt,hi] at h ⊢ <;> omega
  rcases h with h|h <;> specialize h j <;> simpa [nxt,e,Ne.symm e] using h

variable [Fintype X]

def box (n : ℕ) (s : Finset X) : Finset (Pt X) :=
  Fintype.piFinset (fun i => if i ∈ s then range n else {0} : X → Finset ℕ)

theorem box_mem {n : ℕ} {x : Pt X} {s : Finset X} :
    x ∈ box n s ↔ ∀ j, if j ∈ s then x j < n else x j = 0 := by
  rw [box, Fintype.mem_piFinset]
  apply forall_congr'
  intro j
  by_cases e : j ∈ s <;> simp [e]

theorem stokes {n : ℕ} {s : Finset X} {i : X} (hi : i ∈ s) (c : Pt X → Z) :
    (∑ x ∈ box n s, (c (nxt x i) - c x)) =
    ∑ x ∈ box n (s.erase i), (c (Function.update x i n) - c x) := by
  have hzero {x : Pt X} (hx : x ∈ box n (s.erase i)) : x i = 0 := by
    simpa using (box_mem.mp hx i)
  have h : (∑ x ∈ box n s, (c (nxt x i) - c x)) =
      ∑ p ∈ box n (s.erase i) ×ˢ range n,
        (c (Function.update p.1 i (p.2+1)) - c (Function.update p.1 i p.2)) := by
    apply sum_nbij' (fun x => (Function.update x i 0, x i)) (fun p => Function.update p.1 i p.2)
    · intro x hx
      apply mem_product.mpr
      refine ⟨box_mem.mpr (fun j => ?_),mem_range.mpr ?_⟩
      · by_cases e : j = i
        · subst j; simp
        simpa [e] using box_mem.mp hx j
      · simpa [hi] using box_mem.mp hx i
    · rintro ⟨x,k⟩ hp
      obtain ⟨hx,hk⟩ := mem_product.mp hp
      apply box_mem.mpr
      intro j
      by_cases e : j = i
      · subst j; simpa [hi] using mem_range.mp hk
      simpa [e] using box_mem.mp hx j
    · intro x _
      simp
    · rintro ⟨x,k⟩ hp
      have z : x i = 0 := hzero (mem_product.mp hp).1
      simp [← z]
    · intro x _
      have eq : nxt x i = Function.update x i (x i+1) := by
        funext j
        by_cases e : j = i
        · subst j; simp [nxt]
        simp [nxt,e,Ne.symm e]
      simp [eq]
  rw [h, sum_product]
  apply sum_congr rfl
  intro x hx
  have z := hzero hx
  have f : Function.update x i 0 = x := by rw [← z, Function.update_eq_self]
  simpa [f] using sum_range_sub (fun k => c (Function.update x i k)) n

def Normed (n : ℕ) (s : Finset X) (c : Chain X) :=
  ∀ a : Pt X, (∀ i ∈ s, a i = 0) → ∑ x ∈ box n s, c (a+x) s = 1

def Good (f : X → Pt X → Z) (s : Finset X) (c : Chain X) :=
  ∀ (x : Pt X) (v : Finset X) (i : X), i ∈ s →
     ∀ e : Z, (∀ y, Cell x v y → f i y = e) → c x v = 0

private theorem normal {n : ℕ} {f : X → Pt X → Z}
    (low : ∀ i x, x i = 0 → f i x = 0)
    (high : ∀ i x, x i = n → f i x = 1) (s : Finset X) :
    ∃ c : Chain X, (∀ x v, d c x v = 0) ∧ Good f s c ∧ Normed n s c := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ v => if v = ∅ then 1 else 0, ?_, ?_, ?_⟩
    · intro x v
      simp [d]
    · intro x v i hi
      exact False.elim (notMem_empty i hi)
    · intro a _
      have r : box n (∅ : Finset X) = {0} := by
        simp [box]
        rfl
      simp [r]
  | @insert i s hi ih =>
    obtain ⟨c,hc,good,norm⟩ := ih
    let e : Chain X := fun x v => f i x * c x v
    refine ⟨d e,dd e,?_,?_⟩
    · intro x v j hj p h
      rcases mem_insert.mp hj with rfl|hj
      · rw [show d e x v = p * d c x v from ?_,hc,mul_zero]
        unfold d
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        dsimp only [e]
        rw [h x (inside _ _),h _ (sides hk (Or.inr (inside _ _))),mul_sub]
      apply sum_eq_zero
      intro k hk
      have z₁ := good x (v.erase k) j hj p (fun y hy => h y (sides hk (Or.inl hy)))
      have z₂ := good (nxt x k) (v.erase k) j hj p (fun y hy => h y (sides hk (Or.inr hy)))
      simp [e,z₁,z₂]
    intro a ha
    let u := insert i s
    have zero : ∀ j ∈ u, a j = 0 := ha
    have eq (j : X) (hj : j ∈ u) :
        (∑ x ∈ box n u, (e (a+nxt x j) (u.erase j) - e (a+x) (u.erase j))) =
        ∑ x ∈ box n (u.erase j),
          (e (Function.update a j n + x) (u.erase j) - e (a+x) (u.erase j)) := by
      refine (stokes (n:=n) hj (fun x => e (a+x) (u.erase j))).trans ?_
      apply sum_congr rfl
      intro x hx
      have z : x j = 0 := by simpa using box_mem.mp hx j
      have h : a + Function.update x j n = Function.update a j n + x := by
        funext k
        by_cases z' : k = j
        · subst k; simp [zero j hj,z]
        simp [z']
      rw [h]
    change ∑ x ∈ box n u, ∑ j ∈ u, (e (nxt (a+x) j) (u.erase j) - e (a+x) (u.erase j)) = 1
    have add (x : Pt X) (j : X) : nxt (a+x) j = a + nxt x j := by
      funext k
      exact Nat.add_assoc .. 
    simp_rw [add]
    rw [sum_comm, sum_congr rfl eq, sum_eq_single_of_mem i (mem_insert_self ..)]
    · have hu : u.erase i = s := erase_insert hi
      rw [hu]
      have za : a i = 0 := zero _ (mem_insert_self ..)
      have zab : ∀ j ∈ s, Function.update a i n j = 0 := by
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        simpa [hji] using zero j (mem_insert_of_mem hj)
      refine Eq.trans ?_ (norm (Function.update a i n) zab)
      apply sum_congr rfl
      intro x hx
      have z : x i = 0 := by simpa [hi] using box_mem.mp hx i
      simp [e,low i (a+x) (by simp [za,z]),high i (Function.update a i n+x) (by simp [z])]
    · intro j hj hji
      have hj' : j ∈ s := (mem_insert.mp hj).resolve_left hji
      apply sum_eq_zero
      intro x hx
      have z : x j = 0 := by simpa using box_mem.mp hx j
      have flat {b : Pt X} (y : Pt X) (hy : Cell b (u.erase j) y) : y j = b j := by
        specialize hy j
        simp at hy
        omega
      have h₁ := good (a+x) (u.erase j) j hj' 0
        (fun y hy => low j y ((flat y hy).trans (by simp [zero j hj,z])))
      have h₂ := good (Function.update a j n+x) (u.erase j) j hj' 1
        (fun y hy => high j y ((flat y hy).trans (by simp [z])))
      simp [e,h₁,h₂]

theorem color (n : ℕ) (F : X → Pt X → Prop) [∀ i, DecidablePred (F i)]
    (h₀ : ∀ i x, x i = 0 → ¬ F i x) (h₁ : ∀ i x, x i = n → F i x) :
    ∃ x : Pt X, (∀ i, x i < n) ∧
      ∀ i, (∃ y, Cell x univ y ∧ F i y) ∧ ∃ y, Cell x univ y ∧ ¬ F i y := by
  let f (i : X) (x : Pt X) : Z := if F i x then 1 else 0
  obtain ⟨c,_,good,norm⟩ := normal (n:=n) (f:=f)
    (fun i x hx => ite_eq_right (h₀ i x hx)) (fun i x hx => ite_eq_left (h₁ i x hx)) univ
  have hn : ∑ x ∈ box n univ, c x univ ≠ 0 := by
    simpa using (norm 0 (fun _ _ => rfl)).trans_ne one_ne_zero
  obtain ⟨x,hx,hc⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨x,fun i => by simpa using box_mem.mp hx i, fun i => ⟨?_,?_⟩⟩
  · by_contra! no
    exact hc (good x univ i (mem_univ _) 0 (fun y hy => ite_eq_right (no y hy)))
  · by_contra! no
    exact hc (good x univ i (mem_univ _) 1 (fun y hy => ite_eq_left (no y hy)))


end Anchors.Cube
end

section
open Filter Topology Finset

namespace Anchors.Cube

theorem zero {X : Type} [Fintype X] [DecidableEq X] (B : ℝ) (hB : 0 < B)
    (f : X → (X → ℝ) → ℝ) (hc : ∀ i, ContinuousOn (f i) (Set.Icc 0 (fun _ => B)))
    (lo : ∀ i x, x ∈ Set.Icc 0 (fun _ => B) → x i = 0 → f i x ≤ 0)
    (hi : ∀ i x, x ∈ Set.Icc 0 (fun _ => B) → x i = B → 0 ≤ f i x) :
    ∃ x ∈ Set.Icc 0 (fun _ => B), ∀ i, f i x = 0 := by
  classical
  let boxR : Set (X → ℝ) := Set.Icc 0 (fun _ => B)
  let step (n : ℕ) := B * (1 / ((n:ℝ)+1))
  let q (n : ℕ) (x : Pt X) (i : X) := (x i:ℝ) * step n
  have ps (n : ℕ) : 0 < step n := by unfold step; positivity
  have mx (n : ℕ) : ((n:ℝ)+1)*step n = B := by
    have np : 0 < (n:ℝ)+1 := by positivity
    dsimp [step]
    field_simp
  have mem (n : ℕ) (x : Pt X) (h : ∀ i, x i ≤ n+1) : q n x ∈ boxR := by
    constructor
    · exact fun i => mul_nonneg (Nat.cast_nonneg _) (ps n).le
    intro i
    exact (mul_le_mul_of_nonneg_right (show (x i:ℝ) ≤ n+1 by exact_mod_cast h i) (ps n).le).trans_eq (mx n)
  let F (n : ℕ) (i : X) (x : Pt X) :=
    x i = n+1 ∨ (x i ≠ 0 ∧ 0 ≤ f i (q n x))
  have ex (n : ℕ) := color (n+1) (F n)
    (by intro i x h; simp [F,h]) (fun _ _ h => Or.inl h)
  choose x hx hx' using ex
  have main (n : ℕ) : q n (x n) ∈ boxR := mem n _ (fun i => (hx n i).le)
  obtain ⟨p,hp,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq main
  refine ⟨p,hp,fun i => ?_⟩
  have cconv {y : ℕ → Pt X} (hy : ∀ n, Cell (x n) univ (y n)) :
      Tendsto (fun l => q (φ l) (y (φ l))) atTop (𝓝[boxR] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_pi_nhds.mpr
      intro j
      have lc : Tendsto (fun l => q (φ l) (x (φ l)) j) atTop (𝓝 (p j)) :=
        tendsto_pi_nhds.mp lim j
      have ls : Tendsto (fun l => step (φ l)) atTop (𝓝 0) := by
        simpa [step, Function.comp_def] using
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul B).comp hφ.tendsto_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lc
        (show Tendsto (fun l => q (φ l) (x (φ l)) j + step (φ l)) atTop (𝓝 (p j))
          by simpa using lc.add ls) ?_ ?_
      · intro l
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hy _ j).1) (ps _).le
      intro l
      have t : y (φ l) j ≤ x (φ l) j + 1 := by simpa using (hy (φ l) j).2
      simpa [q,add_mul] using mul_le_mul_of_nonneg_right
        (Nat.cast_le (α:=ℝ) |>.mpr t) (ps (φ l)).le
    · apply Eventually.of_forall
      intro l
      apply mem
      intro j
      have t : y (φ l) j ≤ x (φ l) j + 1 := by simpa using (hy (φ l) j).2
      exact t.trans (Nat.succ_le_succ (Nat.le_of_lt_succ (hx _ _)))
  have yr (y : ℕ → Pt X) (hy : ∀ n, Cell (x n) univ (y n)) (n : ℕ) :
      q n (y n) ∈ boxR := by
    apply mem
    intro j
    have t : y n j ≤ x n j + 1 := by simpa using (hy n j).2
    exact t.trans (Nat.succ_le_succ (Nat.le_of_lt_succ (hx _ _)))
  apply le_antisymm
  · choose y hy hs using fun n => (hx' n i).2
    have hlim : Tendsto (fun l => f i (q (φ l) (y (φ l)))) atTop (𝓝 (f i p)) :=
      Tendsto.comp (f := fun l => q (φ l) (y (φ l))) (g := f i) (hc i p hp) (cconv hy)
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro l
    by_cases e : y (φ l) i = 0
    · exact lo i _ (yr y hy _) (by simp [q,e])
    exact le_of_not_ge (fun z => hs _ (Or.inr ⟨e,z⟩))
  · choose y hy hs using fun n => (hx' n i).1
    have hlim : Tendsto (fun l => f i (q (φ l) (y (φ l)))) atTop (𝓝 (f i p)) :=
      Tendsto.comp (f := fun l => q (φ l) (y (φ l))) (g := f i) (hc i p hp) (cconv hy)
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro l
    rcases hs (φ l) with e|e
    · exact hi i _ (yr y hy _) (by simp [q,e,mx])
    exact e.2

end Anchors.Cube
end

section
open Finset
namespace HM11Outer

def Port (B C : ℕ) : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty I] [Nonempty X] (A : X → Finset I) (b : ℕ),
    1 ≤ b → Fintype.card I ≤ 2^b → (∀ x, 10 * (A x).card ≤ Fintype.card I) →
    ∃ (S : Finset I) (w : I → ℝ) (H : Fin B → Finset I) (M : Fin B → Finset X),
      (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i) = 1 ∧
      (∀ x, (∑ i ∈ S, if i ∈ A x then w i else 0) ≤ 1/2) ∧
      (∀ i ∈ S, ∃ a, i ∈ H a) ∧ (∀ a, (M a).card ≤ C*b) ∧
      (∀ a, ∀ i ∈ H a, ∀ j ∈ H a, i ≠ j → ∃ x ∈ M a, i ∈ A x ∧ j ∉ A x)

end HM11Outer

open Finset
namespace HM11Outer

def Separated {I X : Type} (A : X → Finset I) (k : ℕ) (D : Finset I) : Prop :=
  ∃ F : Finset X, F.card ≤ k ∧
    ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∃ x ∈ F, i ∈ A x ∧ j ∉ A x

noncomputable def sign (s : Bool) : ℝ := if s then 1 else -1

def PortRad : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty I] [Nonempty X] (A : X → Finset I) (b : ℕ),
    1 ≤ b → Fintype.card I ≤ 2^b →
    ∀ (w : I → ℝ), (∀ i, 0 ≤ w i) →
    ∀ (M : ℝ), (∀ D, Separated A (4096*b) D → (∑ i ∈ D, w i) ≤ M) →
    ∀ u : (I → Bool) → X,
      (∑ σ : I → Bool, ∑ i ∈ A (u σ), w i * sign (σ i)) / Fintype.card (I → Bool)
        ≤ (∑ i, w i)/128 + 2^25*M

end HM11Outer

noncomputable section
open Finset
open scoped Classical
namespace HM11Outer

def mass {I : Type} [Fintype I] (π : I → ℝ) (s : I → Bool) : ℝ :=
  ∏ i, if s i then π i else 1 - π i

def PortSample : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty I] [Nonempty X] (A : X → Finset I) (b : ℕ),
    1 ≤ b → Fintype.card I ≤ 2^b →
    ∃ (π : I → ℝ) (d : (I → Bool) → Finset I → ℝ) (M : (I → Bool) → ℝ),
      (∀ i, 0 < π i ∧ π i ≤ 1) ∧
      (∀ s D, 0 ≤ d s D) ∧
      (∀ s, (∑ D, d s D) = 1) ∧
      (∀ s D, 0 < d s D → Separated A (4096*b) D ∧ ∀ i ∈ D, s i = true) ∧
      (∀ i, (1/2^80 : ℝ) * π i ≤
        ∑ s, mass π s * ∑ D, if i ∈ D then d s D else 0) ∧
      (∀ s H, Separated A (4096*b) H →
        (∑ i ∈ H, if s i = true ∧ π i ≠ 1 then 1 / π i else 0) ≤ M s) ∧
      (∑ s, mass π s * M s) ≤ 2 * (1/2^80 : ℝ) * Fintype.card I

end HM11Outer
end

noncomputable section
open Finset
namespace HM11Outer.Rademacher

variable {I X Ω : Type} [DecidableEq I] [Fintype Ω]

def orient (A : X → Finset I) (x : X) (i j : I) : ℝ :=
  if i ∈ A x ∧ j ∉ A x then 1 else 0

def gap (A : X → Finset I) (u : Ω → X) (i j : I) : ℝ :=
  (∑ s, orient A (u s) i j) / Fintype.card Ω

private def remain (A : X → Finset I) (x : X) (S : Finset (I × I)) :=
  S.filter fun p => ¬ (p.1 ∈ A x ∧ p.2 ∉ A x)

private theorem chooseCut [Nonempty Ω] (A : X → Finset I) (u : Ω → X)
    (S : Finset (I × I)) (h : ∀ e ∈ S, 1/1024 ≤ gap A u e.1 e.2) :
    ∃ x, 1024 * (remain A x S).card ≤ 1023*S.card := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have avg (e : I × I) (he : e ∈ S) :
      (Fintype.card Ω : ℝ)/1024 ≤ ∑ s, orient A (u s) e.1 e.2 := by
    have hx := (le_div_iff₀ hc).mp (h e he)
    linarith
  have ht : (∑ _e ∈ S, (Fintype.card Ω : ℝ)/1024) ≤
      ∑ e ∈ S, ∑ s, orient A (u s) e.1 e.2 := sum_le_sum avg
  rw [sum_comm, sum_const, nsmul_eq_mul] at ht
  have hh : (∑ _s : Ω, (S.card : ℝ)/1024) ≤
      ∑ s, ∑ e ∈ S, orient A (u s) e.1 e.2 := by
    rw [sum_const, nsmul_eq_mul,card_univ]
    linarith
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty hh
  have hc' : ((remain A (u s) S).card : ℝ) + (∑ e ∈ S, orient A (u s) e.1 e.2)
      = S.card := by
    unfold remain
    rw [← sum_boole, ← sum_add_distrib]
    suffices ∀ p : I × I, (if ¬ (p.1 ∈ A (u s) ∧ p.2 ∉ A (u s)) then (1:ℝ) else 0)
        + orient A (u s) p.1 p.2 = 1 by simp only [this, sum_const, nsmul_eq_mul, mul_one]
    intro p
    unfold orient
    by_cases hg : p.1 ∈ A (u s) ∧ p.2 ∉ A (u s)
    · simp [hg]
    · simp only [hg, not_false_eq_true, ite_false, ite_true, add_zero]
  refine ⟨u s, ?_⟩
  have hj : (1024:ℝ) * (remain A (u s) S).card ≤ 1023*S.card := by linarith
  exact_mod_cast hj

variable [DecidableEq X]

private theorem manyCuts [Nonempty Ω] (A : X → Finset I) (u : Ω → X)
    (S : Finset (I × I)) (h : ∀ e ∈ S, 1/1024 ≤ gap A u e.1 e.2) (k : ℕ) :
    ∃ (L : Finset X) (T : Finset (I × I)), L.card ≤ k ∧ T ⊆ S ∧
      (1024 + k) * T.card ≤ 1024 * S.card ∧
      ∀ e ∈ S, e ∉ T → ∃ x ∈ L, e.1 ∈ A x ∧ e.2 ∉ A x := by
  induction k with
  | zero =>
    exact ⟨∅,S,by simp,Subset.rfl,by simp,fun e he hn => (hn he).elim⟩
  | succ k ih =>
    obtain ⟨L,T,hL,hT,hc,hd⟩ := ih
    obtain ⟨x,hx⟩ := chooseCut A u T (fun e he => h e (hT he))
    have hj : (remain A x T).card ≤ T.card := card_filter_le _ _
    refine ⟨insert x L, remain A x T, (card_insert_le _ _).trans (by omega),
      (filter_subset _ T).trans hT, ?_, ?_⟩
    · have hm := Nat.mul_le_mul_left k hj
      rw [Nat.add_mul,Nat.succ_mul k]
      rw [Nat.add_mul] at hc
      omega
    · intro e he hn
      by_cases het : e ∈ T
      · refine ⟨x,mem_insert_self _ _, ?_⟩
        by_contra hh
        exact hn (mem_filter.mpr ⟨het,hh⟩)
      · obtain ⟨y,hy,hye⟩ := hd e he het
        exact ⟨y,mem_insert_of_mem hy,hye⟩

private theorem cutBlocks [Nonempty Ω] (A : X → Finset I) (u : Ω → X)
    (S : Finset (I × I)) (h : ∀ e ∈ S, 1/1024 ≤ gap A u e.1 e.2) (b : ℕ) :
    ∃ (L : Finset X) (T : Finset (I × I)), L.card ≤ 4096*b ∧ T ⊆ S ∧
      5^b * T.card ≤ S.card ∧ ∀ e ∈ S, e ∉ T → ∃ x ∈ L, e.1 ∈ A x ∧ e.2 ∉ A x := by
  induction b with
  | zero => exact ⟨∅,S,by simp,Subset.rfl,by simp,fun e he hn => (hn he).elim⟩
  | succ b ih =>
    obtain ⟨L,T,hL,hT,hc,hd⟩ := ih
    obtain ⟨M,U,hM,hU,hv,hu⟩ := manyCuts A u T (fun e he => h e (hT he)) 4096
    refine ⟨L ∪ M,U,(card_union_le _ _).trans ?_, hU.trans hT, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (show 5*U.card ≤ T.card by omega)).trans hc
    · intro e he hn
      by_cases het : e ∈ T
      · obtain ⟨x,hx,hxe⟩ := hu e het hn
        exact ⟨x,mem_union_right _ hx,hxe⟩
      · obtain ⟨x,hx,hxe⟩ := hd e he het
        exact ⟨x,mem_union_left _ hx,hxe⟩

theorem encode [Nonempty Ω] [Fintype I] (A : X → Finset I) (u : Ω → X)
    {b : ℕ} (hb : 1 ≤ b) (hn : Fintype.card I ≤ 2^b) (D : Finset I)
    (h : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → 1/1024 ≤ gap A u i j) :
    Separated A (4096*b) D := by
  have hs (e : I × I) (he : e ∈ D.offDiag) : 1/1024 ≤ gap A u e.1 e.2 := by
    obtain ⟨hi,hj,hij⟩ := mem_offDiag.mp he
    exact h _ hi _ hj hij
  obtain ⟨L,T,hL,_,hc,hd⟩ := cutBlocks A u D.offDiag hs b
  have hcard : D.offDiag.card < 5^b := by
    calc
      _ ≤ Fintype.card (I × I) := card_le_univ _
      _ ≤ (2:ℕ)^b * 2^b := by rw [Fintype.card_prod]; exact Nat.mul_le_mul hn hn
      _ < 5^b := by rw [← mul_pow]; exact Nat.pow_lt_pow_left (by decide) (by omega)
  refine ⟨L,hL,fun i hi j hj hij => hd (i,j) (mem_offDiag.mpr ⟨hi,hj,hij⟩) ?_⟩
  intro hm
  have hpos : 1 ≤ T.card := card_pos.mpr ⟨_,hm⟩
  have h1 := Nat.mul_le_mul_left (5^b) hpos
  rw [Nat.mul_one] at h1
  exact not_lt_of_ge (h1.trans hc) hcard


end HM11Outer.Rademacher
end

noncomputable section
open Finset
namespace HM11Outer.Rademacher

variable {I X : Type} [Fintype I] [DecidableEq I]

private theorem orth (i j : I) :
    (∑ σ : I → Bool, sign (σ i) * sign (σ j)) =
      if i = j then (Fintype.card (I → Bool) : ℝ) else 0 := by
  split
  · next h =>
      subst j
      have he (σ : I → Bool) : sign (σ i) * sign (σ i) = 1 := by
        cases e : σ i <;> simp [sign]
      simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]
  · next hij =>
      let g (σ : I → Bool) := fun a => if a = i then !(σ a) else σ a
      have hg : Function.Involutive g := by
        intro σ
        funext a
        by_cases h : a = i <;> simp [g,h]
      have hh (σ : I → Bool) : sign (σ i) * sign (σ j) =
          -(sign (g σ i) * sign (g σ j)) := by
        have ne := Ne.symm hij
        cases h : σ i <;> cases h' : σ j <;> simp [g,h,h',ne,sign]
      have hx := Fintype.sum_bijective g hg.bijective
        (fun σ => sign (σ i) * sign (σ j)) (fun σ => -(sign (σ i)*sign (σ j))) hh
      rw [sum_neg_distrib] at hx
      linarith

private theorem secondMoment (S : Finset I) :
    (∑ σ : I → Bool, (∑ j ∈ S, sign (σ j))^2) =
      (S.card : ℝ) * Fintype.card (I → Bool) := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ σ : I → Bool, sign (σ i) * sign (σ j) := by
      refine sum_congr rfl fun i _ => sum_comm
    _ = _ := by simp [orth]

def mark (A : X → Finset I) (u : (I → Bool) → X) (i : I) (σ : I → Bool) : ℝ :=
  if i ∈ A (u σ) then 1 else 0

def prob (A : X → Finset I) (u : (I → Bool) → X) (i : I) :=
  (∑ σ, mark A u i σ) / Fintype.card (I → Bool)

def corr (A : X → Finset I) (u : (I → Bool) → X) (i j : I) :=
  (∑ σ, mark A u i σ * sign (σ j)) / Fintype.card (I → Bool)

private theorem unitCorr (A : X → Finset I) (u : (I → Bool) → X) (i j : I) :
    corr A u i j ≤ 1 := by
  have hc : (0:ℝ) < Fintype.card (I → Bool) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ _σ : I → Bool, (1:ℝ) := by
      refine sum_le_sum fun σ _ => ?_
      cases h : σ j <;> unfold mark <;> split <;> norm_num [sign]
    _ = _ := by simp

private theorem probRange (A : X → Finset I) (u : (I → Bool) → X) (i : I) :
    0 ≤ prob A u i ∧ prob A u i ≤ 1 := by
  have hc : (0:ℝ) < Fintype.card (I → Bool) := by exact_mod_cast Fintype.card_pos
  refine ⟨div_nonneg (sum_nonneg fun σ _ => ?_) hc.le,(div_le_iff₀ hc).mpr ?_⟩
  · unfold mark; split <;> norm_num
  calc
    _ ≤ ∑ _σ : I → Bool, (1:ℝ) := by
      refine sum_le_sum fun σ _ => ?_
      unfold mark; split <;> norm_num
    _ = _ := by simp

private theorem fewLarge (A : X → Finset I) (u : (I → Bool) → X) (i : I)
    (S : Finset I) (h : ∀ j ∈ S, 1/256 ≤ corr A u i j) : S.card ≤ 65536 := by
  let n : ℝ := Fintype.card (I → Bool)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  let t (σ : I → Bool) := ∑ j ∈ S, sign (σ j)
  have hl : (S.card : ℝ) * (1/256 * n) ≤ ∑ σ, mark A u i σ * t σ := by
    calc
      _ = ∑ _j ∈ S, (1/256 * n) := by simp
      _ ≤ ∑ j ∈ S, ∑ σ, mark A u i σ * sign (σ j) := by
        refine sum_le_sum fun j hj => (le_div_iff₀ hn).mp (h j hj)
      _ = _ := by rw [sum_comm]; simp only [t,mul_sum]
  have hr : ∑ σ, 512 * (mark A u i σ * t σ) ≤
      ∑ σ, (t σ ^ 2 + 65536) := by
    refine sum_le_sum fun σ _ => ?_
    unfold mark
    split
    · nlinarith [sq_nonneg (t σ - 256)]
    · nlinarith [sq_nonneg (t σ)]
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hr
  have he : (∑ σ, t σ ^ 2) = S.card * n := secondMoment S
  rw [he] at hr
  have h' : (S.card : ℝ) * n ≤ 65536 * n := by
    change 512 * _ ≤ (S.card : ℝ)*n+n*65536 at hr
    linarith
  have h'' := (mul_le_mul_iff_left₀ hn).mp h'
  exact_mod_cast h''

def distance (A : X → Finset I) (u : (I → Bool) → X) (i j : I) :=
  gap A u i j + gap A u j i

private theorem close (A : X → Finset I) (u : (I → Bool) → X) (i j : I) :
    corr A u j j ≤ corr A u i j + distance A u i j := by
  unfold corr distance gap
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  by_cases hi : i ∈ A (u σ) <;> by_cases hj : j ∈ A (u σ) <;>
    cases h : σ j <;> norm_num [mark,orient,hi,hj,sign]

private theorem diff (A : X → Finset I) (u : (I → Bool) → X) (i j : I) :
    prob A u i - prob A u j = gap A u i j - gap A u j i := by
  unfold prob gap
  rw [← sub_div,← sub_div,← sum_sub_distrib,← sum_sub_distrib]
  refine congrArg (fun a : ℝ => a / Fintype.card (I → Bool)) (sum_congr rfl ?_)
  intro σ _
  by_cases hi : i ∈ A (u σ) <;> by_cases hj : j ∈ A (u σ) <;> simp [mark,orient,hi,hj]

private theorem packCore (A : X → Finset I) (u : (I → Bool) → X)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset I)
    (hhi : ∀ i ∈ S, 1/128 < corr A u i i) :
    ∃ D ⊆ S, (∑ i ∈ S, w i) ≤ 65536 * ∑ i ∈ D, w i ∧
      ∀ i ∈ D, ∀ j ∈ D, i ≠ j → 1/256 < distance A u i j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image S w hs
      let T := S.filter fun j => distance A u i j ≤ 1/256
      have hT : T ⊆ S := filter_subset _ _
      have hit : i ∈ T := by
        apply mem_filter.mpr
        refine ⟨hi, ?_⟩
        have hzero : gap A u i i = 0 := by simp [gap,orient]
        norm_num [distance,hzero]
      have ht : T.card ≤ 65536 := by
        apply fewLarge A u i T
        intro j hj
        have hj' := hhi j (hT hj)
        have hh : distance A u i j ≤ 1/256 := (mem_filter.mp hj).2
        linarith [close A u i j]
      have hsub : S \ T ⊂ S := by
        refine ⟨sdiff_subset, fun h => ?_⟩
        exact (mem_sdiff.mp (h hi)).2 hit
      obtain ⟨D,hD,hval,hsep⟩ := ih _ hsub (fun j hj => hhi j (mem_sdiff.mp hj).1)
      have hind : i ∉ D := fun h => (mem_sdiff.mp (hD h)).2 hit
      have hfar (j : I) (hj : j ∈ D) : 1/256 < distance A u i j := by
        obtain ⟨hj',hj''⟩ := mem_sdiff.mp (hD hj)
        exact lt_of_not_ge fun h => hj'' (mem_filter.mpr ⟨hj',h⟩)
      refine ⟨insert i D, insert_subset hi (hD.trans sdiff_subset), ?_, ?_⟩
      · have ht' : ∑ j ∈ T, w j ≤ 65536 * w i := by
          calc
            _ ≤ ∑ _j ∈ T, w i := sum_le_sum (fun j hj => hm j (hT hj))
            _ = (T.card : ℝ) * w i := by simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (hw i)
        rw [sum_insert hind,← sum_sdiff hT]
        linarith
      · intro j hjm l hlm hjl
        rcases mem_insert.mp hjm with rfl | hj <;> rcases mem_insert.mp hlm with rfl | hl
        · exact (hjl rfl).elim
        · exact hfar l hl
        · rw [distance,add_comm]
          exact hfar j hj
        · exact hsep j hj l hl hjl
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅,Subset.rfl,by simp,by simp⟩

variable [DecidableEq X] {b : ℕ}

private theorem oneBand (A : X → Finset I) (u : (I → Bool) → X)
    (hb : 1 ≤ b) (hn : Fintype.card I ≤ 2^b)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (M : ℝ)
    (hM : ∀ D, Separated A (4096*b) D → (∑ i ∈ D, w i) ≤ M)
    (S : Finset I) (hhi : ∀ i ∈ S, 1/128 < corr A u i i)
    (hd : ∀ i ∈ S, ∀ j ∈ S, prob A u j ≤ prob A u i + 1/512) :
    ∑ i ∈ S, w i ≤ 65536 * M := by
  obtain ⟨D,hD,hval,hsep⟩ := packCore A u w hw S hhi
  refine hval.trans (mul_le_mul_of_nonneg_left (hM D (encode A u hb hn D ?_)) (by norm_num))
  intro i hi j hj hne
  have h := hsep i hi j hj hne
  unfold distance at h
  linarith [hd i (hD hi) j (hD hj),diff A u i j]

private theorem bands (A : X → Finset I) (u : (I → Bool) → X)
    (hb : 1 ≤ b) (hn : Fintype.card I ≤ 2^b)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (M : ℝ)
    (hM : ∀ D, Separated A (4096*b) D → (∑ i ∈ D, w i) ≤ M)
    (k : ℕ) (S : Finset I) (hhi : ∀ i ∈ S, 1/128 < corr A u i i)
    (hd : ∀ i ∈ S, prob A u i ≤ ((k:ℝ)+1)/512) :
    ∑ i ∈ S, w i ≤ ((k:ℝ)+1)*(65536*M) := by
  induction k generalizing S with
  | zero =>
    norm_num only [Nat.cast_zero,zero_add,one_mul] at hd ⊢
    apply oneBand A u hb hn w hw M hM S hhi
    intro i _ j hj
    linarith [(probRange A u i).1,hd j hj]
  | succ k ih =>
    let T := S.filter fun i => prob A u i ≤ ((k:ℝ)+1)/512
    have hs : T ⊆ S := filter_subset _ _
    have h1 := ih T (fun i hi => hhi i (hs hi)) (fun _ hi => (mem_filter.mp hi).2)
    have h2 : (∑ i ∈ S \ T, w i) ≤ 65536 * M := by
      apply oneBand A u hb hn w hw M hM (S \ T) (fun i hi => hhi i (mem_sdiff.mp hi).1)
      intro i hi j hj
      obtain ⟨his,hit⟩ := mem_sdiff.mp hi
      have hlt : ((k:ℝ)+1)/512 < prob A u i :=
        lt_of_not_ge fun h => hit (mem_filter.mpr ⟨his,h⟩)
      have hh := hd j (mem_sdiff.mp hj).1
      rw [Nat.cast_succ] at hh
      linarith
    rw [← sum_sdiff hs, Nat.cast_succ]
    linarith

omit [DecidableEq X] in
private theorem corrSum (A : X → Finset I) (u : (I → Bool) → X) (w : I → ℝ) :
    (∑ σ : I → Bool, ∑ i ∈ A (u σ), w i * sign (σ i)) / Fintype.card (I → Bool)
      = ∑ i, w i * corr A u i i := by
  have h (σ : I → Bool) :
      (∑ i ∈ A (u σ), w i * sign (σ i)) = ∑ i, w i * (mark A u i σ * sign (σ i)) := by
    rw [← show univ.filter (fun i => i ∈ A (u σ)) = A (u σ) by ext; simp, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A (u σ) <;> simp [mark,hi]
  simp_rw [h]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold corr
  rw [← mul_sum,mul_div_assoc]

theorem portRad : PortRad := by
  intro Y Z fY dY fZ dZ nY nZ A m hm hn w hw M hM u
  let S := univ.filter fun i => 1/128 < corr A u i i
  have hS : (∑ i ∈ S, w i) ≤ 2^25*M := by
    have hhi : ∀ i ∈ S, 1/128 < corr A u i i := fun _ hi => (mem_filter.mp hi).2
    have hd : ∀ i ∈ S, prob A u i ≤ ((511:ℝ)+1)/512 := by
      intro i _
      linarith [(probRange A u i).2]
    have he := bands A u hm hn w hw M hM 511 S hhi (by simpa using hd)
    norm_num at he ⊢
    linarith
  rw [corrSum A u w]
  calc
    _ ≤ ∑ i, (w i/128 + if i ∈ S then w i else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : i ∈ S
      · rw [ite_eq_left h]
        exact (mul_le_of_le_one_right (hw i) (unitCorr A u i i)).trans
          (le_add_of_nonneg_left (div_nonneg (hw i) (by norm_num)))
      · have hh : corr A u i i ≤ 1/128 := le_of_not_gt fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
        rw [ite_eq_right h,add_zero]
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh (hw i)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_div,← sum_filter]
      simpa using add_le_add_right hS ((∑ i, w i)/128)


end HM11Outer.Rademacher
end

noncomputable section
open Finset
open scoped Classical
namespace HM11Outer.Sample

structure Law (α : Type) [Fintype α] where
  p : α → ℝ
  nn : ∀ i, 0 ≤ p i
  one : ∑ i, p i = 1

namespace Law

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def E (μ : Law α) (f : α → ℝ) : ℝ := ∑ x, μ.p x * f x

@[simp] theorem const (μ : Law α) (a : ℝ) : μ.E (fun _ => a) = a := by
  rw [E, ← sum_mul, μ.one, one_mul]

theorem cong (μ : Law α) {f g : α → ℝ} (h : ∀ x, f x = g x) : μ.E f = μ.E g :=
  congrArg _ (funext h)

theorem mono (μ : Law α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : μ.E f ≤ μ.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nn _)

theorem pos (μ : Law α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.E f :=
  sum_nonneg fun x _ => mul_nonneg (μ.nn _) (h x)

theorem le (μ : Law α) {f : α → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : μ.E f ≤ a :=
  (μ.mono h).trans_eq (μ.const _)

theorem ge (μ : Law α) {f : α → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ μ.E f :=
  (μ.const _).symm.trans_le (μ.mono h)

theorem add (μ : Law α) (f g : α → ℝ) :
    μ.E (fun x => f x + g x) = μ.E f + μ.E g := by simp [E,mul_add,sum_add_distrib]

theorem sub (μ : Law α) (f g : α → ℝ) :
    μ.E (fun x => f x - g x) = μ.E f - μ.E g := by simp [E,mul_sub,sum_sub_distrib]

theorem scale (μ : Law α) (a : ℝ) (f : α → ℝ) :
    μ.E (fun x => a * f x) = a * μ.E f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mulc (μ : Law α) (f : α → ℝ) (a : ℝ) :
    μ.E (fun x => f x * a) = μ.E f * a := by simp [E,sum_mul,mul_assoc]

theorem flip (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    μ.E (fun x => ν.E (f x)) = ν.E (fun y => μ.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sumE (μ : Law α) {U : Type} (S : Finset U) (f : α → U → ℝ) :
    μ.E (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, μ.E (fun x => f x i) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem good (μ : Law α) (f : α → ℝ) :
    ∃ x, 0 < μ.p x ∧ μ.E f ≤ f x := by
  have hne : ∃ x, 0 < μ.p x := by
    by_contra! h
    have he : (∑ x, μ.p x) ≤ ∑ _x : α, (0:ℝ) := sum_le_sum fun x _ => h x
    rw [μ.one,sum_const_zero] at he
    norm_num at he
  obtain ⟨a,ha⟩ := hne
  by_contra! h
  have he : (∑ x, μ.p x * f x) < ∑ x, μ.p x * μ.E f := by
    refine sum_lt_sum ?_ ⟨a,mem_univ _,mul_lt_mul_of_pos_left (h a ha) ha⟩
    intro x _
    rcases lt_or_eq_of_le (μ.nn x) with hx | hx
    · exact mul_le_mul_of_nonneg_left (h x hx).le hx.le
    · rw [← hx,zero_mul,zero_mul]
  rw [← sum_mul,μ.one,one_mul] at he
  exact (lt_irrefl (μ.E f)) he

def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  p _ := 1 / Fintype.card α
  nn _ := by positivity
  one := by
    have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
    rw [sum_const,card_univ,nsmul_eq_mul]
    field_simp

theorem average [Nonempty α] (f : α → ℝ) :
    (uniform α).E f = (∑ i, f i)/Fintype.card α := by
  simp only [E,uniform,← mul_sum]
  ring

def pair (μ : Law α) (ν : Law β) : Law (α × β) where
  p x := μ.p x.1 * ν.p x.2
  nn _ := mul_nonneg (μ.nn _) (ν.nn _)
  one := by rw [Fintype.sum_prod_type]; simp [← mul_sum,ν.one,μ.one]

theorem pairE (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    (μ.pair ν).E f = μ.E (fun x => ν.E (fun y => f (x,y))) := by
  simp only [E,pair,Fintype.sum_prod_type,mul_sum,mul_assoc]

variable {I : Type} [Fintype I] [DecidableEq I]

def product (v : I → Law α) : Law (I → α) where
  p s := ∏ i, (v i).p (s i)
  nn _ := prod_nonneg fun i _ => (v i).nn _
  one := by
    rw [← Fintype.prod_sum (κ := fun _ : I => α) (fun i x => (v i).p x)]
    simp [Law.one]

theorem coordinate (v : I → Law α) (i : I) (f : α → ℝ) :
    (product v).E (fun s => f (s i)) = (v i).E f := by
  let g (j : I) (x : α) := (v j).p x * if j = i then f x else 1
  calc
    _ = ∑ s : I → α, ∏ j, g j (s j) := by
      refine sum_congr rfl fun s _ => ?_
      simp only [g,prod_mul_distrib]
      simp [product]
    _ = ∏ j, ∑ x, g j x := (Fintype.prod_sum (κ := fun _ : I => α) g).symm
    _ = ∏ j : I, if j = i then (v i).E f else 1 := by
      refine prod_congr rfl fun j _ => ?_
      by_cases h : j = i
      · subst j
        simp [g,E]
      · simp [g,h,Law.one]
    _ = _ := by simp

def mix (c : I → Bool) (s t : I → α) (i : I) := if c i then s i else t i

theorem exchange (v : I → Law α) (c : I → Bool) (f : (I → α) → (I → α) → ℝ) :
    (product v).E (fun s => (product v).E fun t => f (mix c s t) (mix c t s)) =
    (product v).E (fun s => (product v).E fun t => f s t) := by
  let g (p : (I → α) × (I → α)) := (mix c p.1 p.2, mix c p.2 p.1)
  have hg : Function.Involutive g := by
    intro p
    apply Prod.ext <;> funext i <;> cases h : c i <;> simp [g,mix,h]
  let μ := product v
  have hh (s t : I → α) : μ.p s * μ.p t = μ.p (mix c s t) * μ.p (mix c t s) := by
    simp only [μ,product,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases h : c i <;> simp [mix,h,mul_comm]
  have ht : (μ.pair μ).E (fun p => f (g p).1 (g p).2) =
      (μ.pair μ).E (fun p => f p.1 p.2) := by
    unfold E
    refine Fintype.sum_bijective g hg.bijective _ _ ?_
    intro p
    exact congrArg (fun a : ℝ => a * f (g p).1 (g p).2) (hh p.1 p.2)
  rw [pairE,pairE] at ht
  exact ht

theorem split (v : I → Law α) (c : I → Bool) (f g : (I → α) → ℝ)
    (hf : ∀ s t, f (mix c s t) = f s)
    (hg : ∀ s t, g (mix c s t) = g t) :
    (product v).E (fun s => f s * g s) = (product v).E f * (product v).E g := by
  have hh := exchange v c (fun s _ => f s * g s)
  simp only [hf,hg,scale,mulc,const] at hh
  exact hh.symm

theorem replace (v : I → Law α) (c : I → Bool) (f g : (I → α) → ℝ)
    (hf : ∀ s t, f (mix c s t) = f s) :
    (product v).E (fun s => f s * (product v).E (fun t => g (mix c s t))) =
      (product v).E (fun s => f s * g s) := by
  have hh := exchange v c (fun s _ => f s * g s)
  simp only [hf,scale,const] at hh
  exact hh

def force (i : I) (a : α) (s : I → α) (j : I) := if j = i then a else s j

theorem forceE [DecidableEq α] (v : I → Law α) (i : I) (a : α) (f : (I → α) → ℝ) :
    (product v).E (fun s => if s i = a then f s else 0) =
      (v i).p a * (product v).E (fun s => f (force i a s)) := by
  let k : I → Bool := fun j => decide (j = i)
  let g (s : I → α) : ℝ := if s i = a then 1 else 0
  let h (s : I → α) := f (force i a s)
  have hg (s t) : g (mix k s t) = g s := by simp [g,mix,k]
  have hh (s t) : h (mix k s t) = h t := by
    unfold h
    apply congrArg f
    funext j
    by_cases hj : j = i <;> simp [force,mix,k,hj]
  have hm : (product v).E g = (v i).p a := by
    have he := coordinate v i (fun x => if x = a then (1:ℝ) else 0)
    change (product v).E g = _ at he
    rw [he]
    simp [E]
  rw [← hm,← split v k g h hg hh]
  refine (product v).cong fun s => ?_
  by_cases hs : s i = a
  · have he : force i a s = s := by
      funext j
      by_cases hj : j = i <;> simp [force,hj,hs]
    simp [g,h,he,hs]
  · simp [g,hs]

theorem detE [DecidableEq α] (v : I → Law α) (i : I) (a : α) (ha : (v i).p a = 1)
    (f : (I → α) → ℝ) :
    (product v).E (fun s => f (force i a s)) = (product v).E f := by
  have hh := forceE v i a f
  rw [ha,one_mul] at hh
  rw [← hh]
  have hz : ∀ t, t ≠ a → (v i).p t = 0 := by
    intro t ht
    have he : (v i).p a + (v i).p t ≤ 1 := by
      have hj := sum_le_sum_of_subset_of_nonneg (f := (v i).p)
        (show ({a,t} : Finset α) ⊆ univ from subset_univ _)
        (fun j _ _ => (v i).nn j)
      simpa [Ne.symm ht,Law.one] using hj
    exact le_antisymm (by linarith) ((v i).nn _)
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s i = a
  · simp only [hs,ite_true]
  · have he : (product v).p s = 0 :=
      prod_eq_zero (mem_univ i) (hz _ hs)
    rw [he,zero_mul,zero_mul]

def indicator (c : I → β) [DecidableEq β] (a : β) (i : I) := decide (c i = a)

def observe [DecidableEq β] (v : I → Law α) (c : I → β) (a : β)
    (f : (I → α) → ℝ) (s : I → α) :=
  (product v).E (fun t => f (mix (indicator c a) s t))

omit [Fintype β] in
theorem observeMix [DecidableEq β] (v : I → Law α) (c : I → β) (a b : β)
    (f : (I → α) → ℝ) (s t : I → α) :
    observe v c a f (mix (indicator c b) s t) =
      observe v c a f (if a = b then s else t) := by
  apply (product v).cong
  intro u
  apply congrArg f
  funext i
  by_cases hi : c i = a
  · by_cases h : a = b <;> simp [mix,indicator,hi,h]
  · simp [mix,indicator,hi]

omit [Fintype β] in
theorem colors [DecidableEq β] (v : I → Law α) (c : I → β) (g : β → (I → α) → ℝ)
    (h : ∀ a b s t, g a (mix (indicator c b) s t) = g a (if a = b then s else t))
    (S : Finset β) :
    (product v).E (fun s => ∏ j ∈ S, g j s) = ∏ j ∈ S, (product v).E (g j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hf (s t) : g i (mix (indicator c i) s t) = g i s := by rw [h,ite_eq_left rfl]
    have hg (s t) : (∏ j ∈ T, g j (mix (indicator c i) s t)) = ∏ j ∈ T, g j t := by
      refine prod_congr rfl fun j hj => ?_
      rw [h, ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))]
    simp_rw [prod_insert hi]
    rw [split v (indicator c i) (g i) (fun s => ∏ j ∈ T, g j s) hf hg,ih]


end Law
end HM11Outer.Sample
end

noncomputable section
open Finset
open scoped Classical
namespace HM11Outer.Sample
open Law

variable {R : ℕ}

def δ : ℝ := 1 / 2^80

theorem dPos : 0 < δ := by unfold δ; positivity

private theorem expGap : Real.exp (-(1:ℝ)/2) ≤ 2/3 := by
  have h := Real.add_one_le_exp (1/2)
  rw [neg_div, Real.exp_neg, ← one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith

private theorem boundExp {p : ℝ} (h : δ ≤ Real.exp (-(p/12))) : p ≤ 960 := by
  have he : (2 : ℝ)^80 ≤ Real.exp 80 := by
    calc
      _ ≤ Real.exp 1 ^ (80:ℕ) := pow_le_pow_left₀ (by norm_num) (by
        linarith [Real.add_one_le_exp 1]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hf : Real.exp (-80) ≤ δ := by
    rw [Real.exp_neg,δ,← one_div]
    exact one_div_le_one_div_of_le (by positivity) he
  have hg := Real.exp_le_exp.mp (hf.trans h)
  linarith

variable {I : Type} [Fintype I] [DecidableEq I]

def bad (v : I → Law Bool) (c : I → Fin R) (f : (I → Bool) → ℝ)
    (a : Fin R) (s : I → Bool) : ℝ :=
  if observe v c a f s < δ / 2 then 1 else 0

theorem badNN (v : I → Law Bool) (c : I → Fin R) (f : (I → Bool) → ℝ)
    (a : Fin R) (s : I → Bool) : 0 ≤ bad v c f a s := by
  unfold bad; split <;> norm_num

set_option maxRecDepth 4096 in
private theorem badCost (v : I → Law Bool) (c : I → Fin R) (f : (I → Bool) → ℝ)
    (a : Fin R) :
    (product v).E (fun s => bad v c f a s * f s) ≤
      (product v).E (bad v c f a) * (δ/2) := by
  have hh (s t) : bad v c f a (mix (indicator c a) s t) = bad v c f a s := by
    rw [bad,observeMix,ite_eq_left rfl]; rfl
  rw [← Law.replace v _ _ f hh, ← Law.mulc]
  apply (product v).mono
  intro s
  change bad v c f a s * observe v c a f s ≤ _
  unfold bad
  split
  · next h => simpa only [one_mul] using h.le
  · simp

private theorem badMoment (v : I → Law Bool) (c : I → Fin R) (f : (I → Bool) → ℝ) :
    (product v).E (fun s => Real.exp (-(∑ a, bad v c f a s)/2)) ≤
      Real.exp (-(∑ a, (product v).E (bad v c f a))/3) := by
  let g (a : Fin R) (s : I → Bool) := Real.exp (-bad v c f a s / 2)
  have hg (a b : Fin R) (s t : I → Bool) : g a (mix (indicator c b) s t) =
      g a (if a = b then s else t) := by
    unfold g bad
    rw [observeMix]
  have hb (a : Fin R) : (product v).E (g a) ≤ Real.exp (- (product v).E (bad v c f a) / 3) := by
    calc
      _ ≤ (product v).E (fun s => 1 - bad v c f a s * (1/3)) := by
        apply (product v).mono
        intro s
        unfold g bad
        split
        · norm_num
          simpa only [neg_div] using expGap
        · simp
      _ ≤ _ := by
        rw [Law.sub, Law.const, Law.mulc]
        linarith [Real.add_one_le_exp (- (product v).E (bad v c f a)/3)]
  simp_rw [← sum_neg_distrib, sum_div, Real.exp_sum]
  rw [colors v c g hg]
  exact prod_le_prod₀ (fun a _ => (product v).pos (fun _ => (Real.exp_pos _).le))
    (fun a _ => hb a)

theorem fewBad (v : I → Law Bool) (c : I → Fin R) (f : (I → Bool) → ℝ)
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (he : δ ≤ (product v).E f) :
    (∑ a, (product v).E (bad v c f a)) ≤ 960 := by
  let μ := product v
  let Z (s : I → Bool) := ∑ a, bad v c f a s
  let p := ∑ a, μ.E (bad v c f a)
  have hn : 0 ≤ p := sum_nonneg fun a _ => μ.pos (fun s => badNN v c f a s)
  have hc : μ.E (fun s => Z s * f s) ≤ p * (δ/2) := by
    simp only [Z,p,sum_mul,Law.sumE]
    exact sum_le_sum fun a _ => badCost v c f a
  apply boundExp
  change δ ≤ Real.exp (-(p/12))
  calc
    _ ≤ (1 + p/4) * μ.E f - (1/2) * μ.E (fun s => Z s * f s) := by
      change δ ≤ μ.E f at he
      nlinarith
    _ = μ.E (fun s => (1 + p/4) * f s - (1/2)*(Z s * f s)) := by
      rw [Law.sub,Law.scale,Law.scale]
    _ ≤ μ.E (fun s => Real.exp (p/4) * Real.exp (- Z s / 2)) := by
      apply μ.mono
      intro s
      rw [← Real.exp_add]
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (p/4 + -Z s / 2)) (hf s).1
      have h2 := mul_le_of_le_one_right (Real.exp_pos (p/4 + -Z s / 2)).le (hf s).2
      linarith
    _ ≤ Real.exp (p/4) * Real.exp (-p/3) := by
      rw [Law.scale]
      exact mul_le_mul_of_nonneg_left (badMoment v c f) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; apply congrArg Real.exp; ring


end HM11Outer.Sample
end

noncomputable section
open Finset
open scoped Classical
namespace HM11Outer.Sample
open Law

abbrev Trial (I : Type) (R : ℕ) := (I → Fin R) × (I → Bool)

variable {I : Type} [Fintype I] [DecidableEq I] {R : ℕ}

def toss (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1) (i : I) : Law Bool where
  p t := if t then π i else 1 - π i
  nn t := by cases t; exact sub_nonneg.mpr (hp _).2; exact (hp _).1.le
  one := by simp

def wt (π : I → ℝ) (a : Fin R) (y : Trial I R) (i : I) : ℝ :=
  if π i = 1 then 1 else if y.1 i = a ∧ y.2 i = true then R / π i else 0

def factor (π : I → ℝ) (a : Fin R) (c : I → Fin R) (i : I) : ℝ :=
  if π i = 1 then 1 else if c i = a then R else 0

omit [Fintype I] [DecidableEq I] in
theorem wtNN (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (a : Fin R) (y : Trial I R) (i : I) : 0 ≤ wt π a y i := by
  unfold wt
  split
  · norm_num
  split
  · exact div_nonneg (Nat.cast_nonneg _) (hp _).1.le
  · exact le_rfl

theorem byPoint (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (a : Fin R) (c : I → Fin R) (i : I) (g : (I → Bool) → ℝ) :
    (product (toss π hp)).E (fun s => wt π a (c,s) i * g s) =
      factor π a c i * (product (toss π hp)).E (fun s => g (force i true s)) := by
  let v := toss π hp
  have ht : (v i).p true = π i := rfl
  by_cases h : π i = 1
  · rw [detE v i true (ht.trans h) g]
    simp [wt,factor,h,v]
  by_cases he : c i = a
  · calc
      _ = (R / π i) * (product v).E (fun s => if s i = true then g s else 0) := by
        rw [← Law.scale]
        refine (product v).cong fun s => ?_
        cases hs : s i <;> simp [wt,h,he,hs]
      _ = _ := by
        rw [forceE v i true g,ht]
        unfold factor
        rw [ite_eq_right h,ite_eq_left he, ← mul_assoc, div_mul_cancel₀ _ (hp i).1.ne']
  · simp [wt,factor,h,he]

theorem refresh (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (a : Fin R) (c : I → Fin R) (i : I) (f : (I → Bool) → ℝ)
    (h : π i = 1 ∨ c i = a) (s : I → Bool) :
    observe (toss π hp) c a f (force i true s) =
      observe (toss π hp) c a (fun t => f (force i true t)) s := by
  let v := toss π hp
  by_cases he : c i = a
  · apply (product v).cong
    intro t
    apply congrArg f
    funext j
    by_cases hj : j = i <;> simp [mix,force,indicator,hj,he]
  have hd : (v i).p true = 1 := h.resolve_right he
  rw [observe,← detE v i true hd]
  apply (product v).cong
  intro t
  apply congrArg f
  funext j
  by_cases hj : j = i <;> simp [mix,force,indicator,hj]

variable [NeZero R]

def colorsLaw (I : Type) [Fintype I] [DecidableEq I] (R : ℕ) [NeZero R] : Law (I → Fin R) :=
  product fun _ : I => uniform (Fin R)

def experiment (R : ℕ) [NeZero R] (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1) :
    Law (Trial I R) := (colorsLaw I R).pair (product (toss π hp))

private theorem factorAvg (π : I → ℝ) (a : Fin R) (i : I) (g : (I → Fin R) → ℝ)
    (hg : ∀ c, g (force i a c) = g c) :
    (colorsLaw I R).E (fun c => factor π a c i * g c) = (colorsLaw I R).E g := by
  by_cases he : π i = 1
  · simp [factor,he]
  calc
    _ = (R:ℝ) * (colorsLaw I R).E (fun c => if c i = a then g c else 0) := by
      rw [← Law.scale]
      refine (colorsLaw I R).cong fun c => ?_
      by_cases hh : c i = a <;> simp [factor,he,hh]
    _ = _ := by
      unfold colorsLaw
      rw [forceE _ i a g]
      simp_rw [hg,uniform,Fintype.card_fin]
      have hr : (R:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
      field_simp

theorem meanWt (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (a : Fin R) (i : I) :
    (experiment R π hp).E (fun y => wt π a y i) = 1 := by
  unfold experiment
  rw [pairE]
  have hf := factorAvg π a i (fun _ => 1) (by simp)
  rw [Law.const] at hf
  refine Eq.trans ((colorsLaw I R).cong ?_) hf
  intro c
  simpa using byPoint π hp a c i (fun _ => 1)

omit [NeZero R] in
private theorem ignoreColor (v : I → Law Bool) (a : Fin R) (c : I → Fin R) (i : I)
    (f : (I → Bool) → ℝ) (s : I → Bool) :
    bad v (force i a c) (fun t => f (force i true t)) a s =
      bad v c (fun t => f (force i true t)) a s := by
  have he : observe v (force i a c) a (fun t => f (force i true t)) s =
      observe v c a (fun t => f (force i true t)) s := by
    apply (product v).cong
    intro t
    apply congrArg f
    funext j
    by_cases hj : j = i <;> simp [force,mix,indicator,hj]
  rw [bad,bad,he]

private theorem meanByColor (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (a : Fin R) (i : I) (f : (I → Bool) → ℝ) :
    (experiment R π hp).E (fun y => wt π a y i * bad (toss π hp) y.1 f a y.2) =
      (colorsLaw I R).E (fun c =>
        (product (toss π hp)).E (bad (toss π hp) c (fun t => f (force i true t)) a)) := by
  let v := toss π hp
  let g (c : I → Fin R) := (product v).E (bad v c (fun t => f (force i true t)) a)
  have hg (c : I → Fin R) : g (force i a c) = g c :=
    (product v).cong (ignoreColor v a c i f)
  unfold experiment
  rw [pairE,← factorAvg π a i g hg]
  apply (colorsLaw I R).cong
  intro c
  dsimp only
  rw [byPoint π hp a c i (bad v c f a)]
  by_cases h : π i = 1 ∨ c i = a
  · refine congrArg (fun z => factor π a c i * z) ((product v).cong ?_)
    intro s
    rw [bad,bad,refresh π hp a c i f h]
  · simp [factor,(not_or.mp h).1,(not_or.mp h).2]

theorem lossColor (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (i : I) (f : (I → Bool) → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (he : δ * π i ≤ (product (toss π hp)).E f)
    (hz : ∀ s, s i ≠ true → f s = 0) :
    (∑ a : Fin R, (experiment R π hp).E
      (fun y => wt π a y i * bad (toss π hp) y.1 f a y.2)) ≤ 960 := by
  let v := toss π hp
  have hp' : δ ≤ (product v).E (fun t => f (force i true t)) := by
    apply (mul_le_mul_iff_right₀ (hp i).1).mp
    have ha := forceE v i true f
    have hb : (v i).p true = π i := rfl
    rw [hb] at ha
    rw [← ha,mul_comm (π i)]
    refine he.trans ((product v).mono ?_)
    intro s
    by_cases h : s i = true <;> simp [h]
    exact (hz s h).le
  simp_rw [meanByColor π hp]
  rw [← Law.sumE]
  exact (colorsLaw I R).le fun c => fewBad v c _ (fun t => hf _) hp'


end HM11Outer.Sample
end

noncomputable section
open Finset
open scoped Classical
namespace HM11Outer.Sample
open Law

variable {I X : Type} [Fintype I] [DecidableEq I] {R : ℕ} [NeZero R]

def swapBits (σ : I → Bool) (y z : Trial I R) : Trial I R :=
  (mix σ y.1 z.1, mix σ y.2 z.2)

private theorem orderPair {C S : Type} [Fintype C] [Fintype S]
    (ν : Law C) (κ : Law S) (f : (C × S) → (C × S) → ℝ) :
    (ν.pair κ).E (fun y => (ν.pair κ).E (f y)) =
      ν.E (fun c => ν.E (fun d => κ.E (fun s => κ.E (fun t => f (c,s) (d,t))))) := by
  simp only [pairE]
  apply ν.cong
  intro c
  exact Law.flip κ ν (fun s d => κ.E (fun t => f (c,s) (d,t)))

theorem invariant (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (σ : I → Bool) (f : Trial I R → Trial I R → ℝ) :
    (experiment R π hp).E (fun y => (experiment R π hp).E
      (fun z => f (swapBits σ y z) (swapBits σ z y))) =
    (experiment R π hp).E (fun y => (experiment R π hp).E (f y)) := by
  unfold experiment colorsLaw
  rw [orderPair,orderPair]
  let v := toss π hp
  let μ := product v
  let h (c d : I → Fin R) := μ.E fun s => μ.E fun t => f (c,s) (d,t)
  refine Eq.trans ?_ (Law.exchange (fun _ : I => uniform (Fin R)) σ h)
  apply Law.cong
  intro c
  apply Law.cong
  intro d
  exact Law.exchange v σ (fun s t => f (mix σ c d,s) (mix σ d c,t))

def fluct (π : I → ℝ) (a : Fin R) (y : Trial I R) (i : I) : ℝ :=
  if π i = 1 then 0 else wt π a y i

omit [Fintype I] [DecidableEq I] [NeZero R] in
private theorem swapScore (π : I → ℝ) (a : Fin R) (σ : I → Bool)
    (y z : Trial I R) (i : I) :
    wt π a (swapBits σ y z) i - wt π a (swapBits σ z y) i =
      fluct π a y i * sign (σ i) - fluct π a z i * sign (σ i) := by
  by_cases h : π i = 1
  · simp [wt,fluct,h]
  · cases hs : σ i <;> simp [wt,fluct,swapBits,mix,sign,h,hs]; ring

def score (A : X → Finset I) (π : I → ℝ) (a : Fin R) (y : Trial I R)
    (σ : I → Bool) (x : X) := ∑ i ∈ A x, fluct π a y i * sign (σ i)

def excess (A : X → Finset I) (π : I → ℝ) (a : Fin R) (u : Trial I R → X)
    (y z : Trial I R) := ∑ i ∈ A (u y), (wt π a y i - wt π a z i)

omit [NeZero R] [DecidableEq I] [Fintype I] in
private theorem splitScore (A : X → Finset I) (π : I → ℝ) (a : Fin R)
    (u : Trial I R → X) (σ : I → Bool) (y z : Trial I R) :
    excess A π a u (swapBits σ y z) (swapBits σ z y) =
      score A π a y σ (u (swapBits σ y z)) - score A π a z σ (u (swapBits σ y z)) := by
  unfold score excess
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => swapScore π a σ y z i

def price (π : I → ℝ) (a : Fin R) (M : (I → Bool) → ℝ) (y : Trial I R) :=
  (∑ i, wt π a y i) / 128 + 2^25 * (R * M y.2)

variable [Nonempty I] [Fintype X] [DecidableEq X] [Nonempty X]

omit [NeZero R] in
private theorem priced (hr : PortRad) (A : X → Finset I)
    (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1) (M : (I → Bool) → ℝ)
    {b : ℕ} (hb : 1 ≤ b) (hn : Fintype.card I ≤ 2^b)
    (hM : ∀ s H, Separated A (4096*b) H →
      (∑ i ∈ H, if s i = true ∧ π i ≠ 1 then 1 / π i else 0) ≤ M s)
    (a : Fin R) (y : Trial I R) (v : (I → Bool) → X) :
    (uniform (I → Bool)).E (fun σ => score A π a y σ (v σ)) ≤ price π a M y := by
  have hw (i : I) : 0 ≤ fluct π a y i := by
    unfold fluct
    split
    · exact le_rfl
    · exact wtNN π hp a y i
  have hs (H) (h : Separated A (4096*b) H) : (∑ i ∈ H, fluct π a y i) ≤ R * M y.2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM y.2 H h) (Nat.cast_nonneg R))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : π i = 1
    · simp [fluct,hi]
    by_cases hs : y.2 i = true
    · by_cases hc : y.1 i = a
      · simp [fluct,wt,hi,hc,hs,div_eq_mul_inv]
      · simp [fluct,wt,hi,hc,hs]
        exact mul_nonneg (Nat.cast_nonneg _) (by have := (hp i).1; positivity)
    · simp [fluct,wt,hi,hs]
  have ht : (∑ i, fluct π a y i) ≤ ∑ i, wt π a y i := by
    refine sum_le_sum fun i _ => ?_
    unfold fluct
    split
    · exact wtNN π hp a y i
    · exact le_rfl
  rw [Law.average]
  exact (hr I X A b hb hn _ hw _ hs v).trans
    (add_le_add_left (div_le_div_of_nonneg_right ht (by norm_num)) _)

omit [NeZero R] [Fintype X] [DecidableEq X] [Nonempty X] [Nonempty I] in
private theorem flipSign (A : X → Finset I) (π : I → ℝ) (a : Fin R)
    (y : Trial I R) (v : (I → Bool) → X) :
    (uniform (I → Bool)).E (fun σ => score A π a y σ (v (fun i => !(σ i)))) =
    - (uniform (I → Bool)).E (fun σ => score A π a y σ (v σ)) := by
  let g (σ : I → Bool) (i : I) := !(σ i)
  have hg : Function.Involutive g := by intro σ; funext i; simp [g]
  rw [Law.average,Law.average,← neg_div,← sum_neg_distrib]
  apply congrArg (fun z : ℝ => z / Fintype.card (I → Bool))
  refine Fintype.sum_bijective g hg.bijective _ _ ?_
  intro σ
  unfold score
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : σ i <;> simp [g,h,sign]

omit [NeZero R] in
private theorem twoPrices (hr : PortRad) (A : X → Finset I)
    (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1) (M : (I → Bool) → ℝ)
    {b : ℕ} (hb : 1 ≤ b) (hn : Fintype.card I ≤ 2^b)
    (hM : ∀ s H, Separated A (4096*b) H →
      (∑ i ∈ H, if s i = true ∧ π i ≠ 1 then 1 / π i else 0) ≤ M s)
    (a : Fin R) (u : Trial I R → X) (y z : Trial I R) :
    (uniform (I → Bool)).E (fun σ =>
      excess A π a u (swapBits σ y z) (swapBits σ z y)) ≤ price π a M y + price π a M z := by
  simp_rw [splitScore]
  rw [Law.sub, sub_eq_add_neg, ← flipSign A π a z (fun σ => u (swapBits σ y z))]
  exact add_le_add (priced hr A π hp M hb hn hM a y _) (priced hr A π hp M hb hn hM a z _)

private theorem commute3 {α β : Type} [Fintype α] [Fintype β] (μ : Law α) (ν : Law β)
    (f : β → α → α → ℝ) :
    ν.E (fun s => μ.E (fun x => μ.E (f s x))) =
      μ.E (fun x => μ.E (fun y => ν.E (fun s => f s x y))) := by
  rw [Law.flip]
  refine μ.cong fun x => ?_
  exact Law.flip ν μ (fun s y => f s x y)

omit [Nonempty I] [Fintype X] [Nonempty X] [DecidableEq X] in
theorem meanTotal (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1) (a : Fin R) :
    (experiment R π hp).E (fun y => ∑ i, wt π a y i) = Fintype.card I := by
  rw [Law.sumE]
  simp [meanWt]

omit [Nonempty I] [Fintype X] [Nonempty X] [DecidableEq X] in
private theorem priceAvg (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1) (M : (I → Bool) → ℝ)
    (hm : (∑ s, mass π s * M s) ≤ 2 * (1/2^80 : ℝ) * Fintype.card I)
    (hR : R = 2^20) (a : Fin R) :
    (experiment R π hp).E (price π a M) ≤ (Fintype.card I : ℝ)/80 := by
  let μ := experiment R π hp
  have hx : μ.E (fun y => M y.2) = ∑ s, mass π s * M s := by
    unfold μ experiment
    rw [pairE]
    exact (colorsLaw I R).const ((product (toss π hp)).E M)
  change μ.E (fun y => (∑ i, wt π a y i) / 128 + 2^25 * (R * M y.2)) ≤ _
  simp_rw [div_eq_mul_inv]
  rw [Law.add,Law.mulc,Law.scale,Law.scale,hx,meanTotal]
  have he : (R:ℝ) = 2^20 := by exact_mod_cast hR
  rw [he]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

theorem paid (hr : PortRad) (A : X → Finset I)
    (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1) (M : (I → Bool) → ℝ)
    {b : ℕ} (hb : 1 ≤ b) (hn : Fintype.card I ≤ 2^b)
    (hM : ∀ s H, Separated A (4096*b) H →
      (∑ i ∈ H, if s i = true ∧ π i ≠ 1 then 1 / π i else 0) ≤ M s)
    (hm : (∑ s, mass π s * M s) ≤ 2 * (1/2^80 : ℝ) * Fintype.card I)
    (hs : ∀ x, 10 * (A x).card ≤ Fintype.card I)
    (hR : R = 2^20) (a : Fin R) (u : Trial I R → X) :
    (experiment R π hp).E (fun y => ∑ i ∈ A (u y), wt π a y i) ≤ (Fintype.card I : ℝ)/8 := by
  let μ := experiment R π hp
  let ν := uniform (I → Bool)
  let q := price π a M
  let m : ℝ := Fintype.card I
  let F := excess A π a u
  let G (σ : I → Bool) (y z : Trial I R) := F (swapBits σ y z) (swapBits σ z y)
  have hq : μ.E q ≤ m/80 := priceAvg π hp M hm hR a
  have hbnd : μ.E (fun y => μ.E (F y)) ≤ m/40 := by
    calc
      _ = ν.E (fun σ => μ.E (fun y => μ.E (G σ y))) := by
        rw [← ν.const (μ.E (fun y => μ.E (F y)))]
        exact ν.cong fun σ => (invariant π hp σ F).symm
      _ = μ.E (fun y => μ.E (fun z => ν.E (fun σ => G σ y z))) := commute3 μ ν G
      _ ≤ μ.E (fun y => μ.E (fun z => q y + q z)) := by
        apply μ.mono
        intro y
        exact μ.mono fun z => twoPrices hr A π hp M hb hn hM a u y z
      _ ≤ _ := by
        simp only [Law.add,Law.const]
        linarith
  have hfirst (y : Trial I R) : (∑ i ∈ A (u y), wt π a y i) ≤ μ.E (F y) + m/10 := by
    have hj : 10 * ((A (u y)).card:ℝ) ≤ m := by unfold m; exact_mod_cast hs (u y)
    have hq' (i : I) : μ.E (fun z => wt π a z i) = 1 := meanWt π hp a i
    unfold F excess
    rw [Law.sumE]
    simp only [Law.sub,Law.const,hq',sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith
  refine (μ.mono hfirst).trans ?_
  rw [Law.add,Law.const]
  change _ ≤ m/8
  linarith


end HM11Outer.Sample
end

noncomputable section
open Finset
open scoped Classical
namespace HM11Outer.Sample
open Law

variable {I X : Type} [DecidableEq I] {k : ℕ}

private theorem sepEmpty (A : X → Finset I) : Separated A k ∅ :=
  ⟨∅, by simp, by simp⟩

private theorem diminish (A : X → Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Finset I) (step : ∀ U ⊆ T, ∃ D, Separated A k D ∧
      (δ/2) * (∑ i ∈ U, w i) ≤ ∑ i ∈ U ∩ D, w i) (n : ℕ) :
    ∃ (H : ℕ → Finset I) (U : Finset I), U ⊆ T ∧ (∀ a, Separated A k (H a)) ∧
      (1 + (n:ℝ)*(δ/2)) * (∑ i ∈ U, w i) ≤ ∑ i ∈ T, w i ∧
      ∀ i ∈ T, i ∉ U → ∃ j < n, i ∈ H j := by
  induction n with
  | zero =>
    exact ⟨fun _ => ∅, T, Subset.rfl, fun _ => sepEmpty A, by simp,
      fun _ hi hh => (hh hi).elim⟩
  | succ n ih =>
    obtain ⟨H,U,hU,hH,hm,hj⟩ := ih
    obtain ⟨D,hD,hd⟩ := step _ hU
    let V := U ∩ D
    have hv : V ⊆ U := inter_subset_left
    refine ⟨fun j => if j = n then D else H j,U \ V,sdiff_subset.trans hU,?_,?_,?_⟩
    · intro a
      dsimp only
      split
      · exact hD
      · exact hH a
    · have he := sum_sdiff (f := w) hv
      have hle : (∑ i ∈ U \ V, w i) ≤ ∑ i ∈ U, w i :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => hw _
      change δ/2 * (∑ i ∈ U, w i) ≤ ∑ i ∈ V, w i at hd
      rw [Nat.cast_succ]
      have hh := mul_le_mul_of_nonneg_left hle
        (show 0 ≤ ((n:ℝ)+1)*(δ/2) from
          mul_nonneg (by positivity) (div_nonneg dPos.le (by norm_num)))
      linarith
    · intro i hi hn
      by_cases hu : i ∈ U
      · have ht : i ∈ V := Classical.byContradiction fun ht => hn (mem_sdiff.mpr ⟨hu,ht⟩)
        exact ⟨n, Nat.lt_succ_self _, by simp [(mem_inter.mp ht).2]⟩
      obtain ⟨j,hjn,hij⟩ := hj _ hi hu
      exact ⟨j, by omega, by simp [hjn.ne,hij]⟩

variable [Fintype I] [DecidableEq X]

def Packet (A : X → Finset I) (b B C : ℕ) : Prop :=
  ∃ (S : Finset I) (w : I → ℝ) (H : Fin B → Finset I) (M : Fin B → Finset X),
      (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i) = 1 ∧
      (∀ x, (∑ i ∈ S, if i ∈ A x then w i else 0) ≤ 1/2) ∧
      (∀ i ∈ S, ∃ a, i ∈ H a) ∧ (∀ a, (M a).card ≤ C*b) ∧
      (∀ a, ∀ i ∈ H a, ∀ j ∈ H a, i ≠ j → ∃ x ∈ M a, i ∈ A x ∧ j ∉ A x)

omit [Fintype I] [DecidableEq X] in
private theorem normalize {b B C : ℕ} (A : X → Finset I)
    (S : Finset I) (w : I → ℝ) (H : Fin B → Finset I)
    (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i ∈ S, w i)
    (hH : ∀ j, Separated A (C*b) (H j))
    (hc : ∀ i ∈ S, ∃ j, i ∈ H j)
    (he : ∀ x, 2*(∑ i ∈ A x, w i) ≤ ∑ i ∈ S, w i) :
    Packet A b B C := by
  unfold Separated at hH
  choose M hm hh using hH
  let z := ∑ i ∈ S, w i
  refine ⟨S,fun i => w i/z,H,M,fun i _ => div_nonneg (hw i) hs.le,?_,?_,hc,hm,hh⟩
  · rw [← sum_div]
    exact div_self hs.ne'
  · intro x
    rw [← sum_filter,← sum_div]
    apply (div_le_iff₀ hs).mpr
    have hle : (∑ i ∈ S.filter (fun i => i ∈ A x), w i) ≤ ∑ i ∈ A x, w i :=
      sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2) fun _ _ _ => hw _
    linarith [he x]

omit [Fintype I] [DecidableEq X] in
private theorem finishPacket {b B C : ℕ} (hB : B = 2^84)
    (A : X → Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Finset I) (ht : 0 < ∑ i ∈ T, w i)
    (he : ∀ x, 4*(∑ i ∈ A x, w i) ≤ ∑ i ∈ T, w i)
    (step : ∀ U ⊆ T, ∃ D, Separated A (C*b) D ∧
      (δ/2) * (∑ i ∈ U, w i) ≤ ∑ i ∈ U ∩ D, w i) : Packet A b B C := by
  obtain ⟨H,U,hU,hH,hv,hc⟩ := diminish A w hw T step B
  have hb : 1 + (B:ℝ)*(δ/2) = 9 := by rw [hB]; norm_num [δ]
  rw [hb] at hv
  have hf := sum_sdiff (f := w) hU
  refine normalize A (T \ U) w (fun i : Fin B => H i.val) hw (by linarith)
    (fun i => hH _) ?_ ?_
  · intro i hi
    obtain ⟨j,hj,hm⟩ := hc i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    exact ⟨⟨j,hj⟩,hm⟩
  · intro x
    linarith [he x]

def marginal (d : (I → Bool) → Law (Finset I)) (i : I) (s : I → Bool) :=
  (d s).E (fun D => if i ∈ D then 1 else 0)

variable {R : ℕ}

def eligible (v : I → Law Bool) (a : Fin R) (y : Trial I R) (f : I → (I → Bool) → ℝ) :=
  univ.filter fun i => δ/2 ≤ observe v y.1 a (f i) y.2

omit [DecidableEq X] in
theorem conditionalStep (v : I → Law Bool) (A : X → Finset I) (k : ℕ)
    (d : (I → Bool) → Law (Finset I))
    (hd : ∀ s D, 0 < (d s).p D → Separated A k D)
    (a : Fin R) (y : Trial I R) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (U : Finset I) (hU : U ⊆ eligible v a y (marginal d)) :
    ∃ D, Separated A k D ∧ δ/2 * (∑ i ∈ U, w i) ≤ ∑ i ∈ U ∩ D, w i := by
  let g (D : Finset I) := ∑ i ∈ U ∩ D, w i
  let s (t) := mix (indicator y.1 a) y.2 t
  let μ := product v
  have he (t : I → Bool) : (d t).E g = ∑ i ∈ U, w i * marginal d i t := by
    have hj (D : Finset I) : g D = ∑ i ∈ U, w i * (if i ∈ D then 1 else 0) := by
      unfold g
      rw [show U ∩ D = U.filter (fun i => i ∈ D) by ext; simp]
      simp [sum_filter]
    change (d t).E (fun D => g D) = _
    simp_rw [hj,Law.sumE,Law.scale,marginal]
  have ha : δ/2 * (∑ i ∈ U, w i) ≤ μ.E (fun t => (d (s t)).E g) := by
    simp_rw [he,Law.sumE,Law.scale]
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp (hU hi)).2 (hw i)
  obtain ⟨t,_,ht⟩ := μ.good (fun t => (d (s t)).E g)
  obtain ⟨D,hD,hh⟩ := (d (s t)).good g
  exact ⟨D,hd _ _ hD, ha.trans (ht.trans hh)⟩

variable [NeZero R]

def lost (π : I → ℝ) (v : I → Law Bool) (f : I → (I → Bool) → ℝ)
    (a : Fin R) (y : Trial I R) : ℝ :=
  ∑ i, wt π a y i * bad v y.1 (f i) a y.2

set_option maxRecDepth 4096 in
omit [NeZero R] [DecidableEq X] in
private theorem eligibleMass (π : I → ℝ) (v : I → Law Bool) (f : I → (I → Bool) → ℝ)
    (a : Fin R) (y : Trial I R) :
    (∑ i ∈ eligible v a y f, wt π a y i) =
      (∑ i, wt π a y i) - lost π v f a y := by
  rw [eligible,sum_filter,lost,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold bad
  by_cases h : δ/2 ≤ observe v y.1 a (f i) y.2
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),mul_zero,sub_zero]
  · have hh : observe v y.1 a (f i) y.2 < δ/2 := not_le.mp h
    rw [ite_eq_right h,ite_eq_left hh,mul_one,sub_self]

omit [DecidableEq X] in
private theorem goodColor (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (f : I → (I → Bool) → ℝ) (hf : ∀ i s, 0 ≤ f i s ∧ f i s ≤ 1)
    (he : ∀ i, δ * π i ≤ (product (toss π hp)).E (f i))
    (hz : ∀ i s, s i ≠ true → f i s = 0) (hR : R = 2^20) :
    ∃ a : Fin R, (experiment R π hp).E (lost π (toss π hp) f a) ≤ (Fintype.card I : ℝ)/100 := by
  let μ := experiment R π hp
  have hs : (∑ a : Fin R, μ.E (lost π (toss π hp) f a)) ≤
      ∑ _a : Fin R, (Fintype.card I : ℝ)/100 := by
    unfold lost
    simp_rw [Law.sumE]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : I, (960:ℝ) :=
        sum_le_sum (fun i _ => lossColor π hp i _ (hf i) (he i) (hz i))
      _ ≤ _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
        have hr : (R:ℝ) = 2^20 := by exact_mod_cast hR
        rw [hr]
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨a,ha⟩

variable [Nonempty I] [Fintype X] [Nonempty X]

private theorem getPacket (hr : PortRad) (A : X → Finset I) (b : ℕ)
    (hb : 1 ≤ b) (hn : Fintype.card I ≤ 2^b) (hs : ∀ x, 10 * (A x).card ≤ Fintype.card I)
    (π : I → ℝ) (hp : ∀ i, 0 < π i ∧ π i ≤ 1)
    (d : (I → Bool) → Law (Finset I))
    (hd : ∀ s D, 0 < (d s).p D → Separated A (4096*b) D)
    (he : ∀ i, δ*π i ≤ (product (toss π hp)).E (marginal d i))
    (hz : ∀ i s, s i ≠ true → marginal d i s = 0)
    (M : (I → Bool) → ℝ)
    (hM : ∀ s H, Separated A (4096*b) H →
      (∑ i ∈ H, if s i = true ∧ π i ≠ 1 then 1 / π i else 0) ≤ M s)
    (hm : (∑ s, mass π s * M s) ≤ 2 * (1/2^80 : ℝ) * Fintype.card I)
    (hR : R = 2^20) {B : ℕ} (hB : B = 2^84) : Packet A b B 4096 := by
  have hf (i : I) (s) : 0 ≤ marginal d i s ∧ marginal d i s ≤ 1 := by
    refine ⟨(d s).pos ?_, (d s).le ?_⟩
    · intro D; split <;> norm_num
    · intro D; split <;> norm_num
  obtain ⟨a,ha⟩ := goodColor π hp _ hf he hz hR
  let ν := experiment R π hp
  let v := toss π hp
  let T (y : Trial I R) := eligible v a y (marginal d)
  let massT (y : Trial I R) := ∑ i ∈ T y, wt π a y i
  let cost (y : Trial I R) (x : X) := ∑ i ∈ A x, wt π a y i
  choose u _ hu using fun y => exists_max_image (univ : Finset X) (cost y) univ_nonempty
  let value (y : Trial I R) := massT y - 4*cost y (u y)
  have htm : ν.E massT = (Fintype.card I:ℝ) - ν.E (lost π v (marginal d) a) := by
    unfold massT T
    simp_rw [eligibleMass]
    rw [Law.sub,meanTotal]
  have hp' : ν.E (fun y => cost y (u y)) ≤ (Fintype.card I:ℝ)/8 :=
    paid hr A π hp M hb hn hM hm hs hR a u
  have hv : 0 < ν.E value := by
    unfold value
    rw [Law.sub,Law.scale,htm]
    change ν.E (lost π v (marginal d) a) ≤ (Fintype.card I:ℝ)/100 at ha
    have hI : (0:ℝ) < Fintype.card I := by positivity
    linarith
  obtain ⟨y,_,hy⟩ := ν.good value
  have hgt : 4*cost y (u y) < massT y := sub_pos.mp (hv.trans_le hy)
  have hw := wtNN π hp a y
  have hnn : 0 ≤ cost y (u y) := sum_nonneg fun i _ => hw i
  refine finishPacket hB A _ hw (T y) (by change 0 < massT y; linarith) ?_
    (conditionalStep v A _ d hd a y _ hw)
  intro x
  exact (mul_le_mul_of_nonneg_left (hu y x (mem_univ _)) (by norm_num : (0:ℝ) ≤ 4)).trans hgt.le

theorem toPort (hr : PortRad) (hp : PortSample) : Port (2^84) 4096 := by
  intro J Z fJ dJ fZ dZ nJ nZ A b hb hn hs
  obtain ⟨π,d,M,hπ,h0,h1,hD,he,hM,hm⟩ := hp J Z A b hb hn
  let d' (s : J → Bool) : Law (Finset J) := ⟨d s,h0 s,h1 s⟩
  have hma (i : J) (s) : marginal d' i s = ∑ D, if i ∈ D then d s D else 0 := by
    unfold marginal
    refine sum_congr rfl fun D _ => ?_
    by_cases h : i ∈ D <;> simp [d',h]
  have he' (i : J) : δ * π i ≤ (product (toss π hπ)).E (marginal d' i) := by
    unfold Law.E
    simp_rw [hma]
    exact he i
  have hz (i : J) (s) (hi : s i ≠ true) : marginal d' i s = 0 := by
    rw [hma]
    apply sum_eq_zero
    intro D _
    split
    · next hj =>
      exact le_antisymm (le_of_not_gt fun h => hi ((hD s D h).2 i hj)) (h0 s D)
    · exact rfl
  exact getPacket hr A b hb hn hs π hπ d' (fun s D h => (hD s D h).1)
    he' hz M hM hm (R := 2^20) rfl rfl

end HM11Outer.Sample
end

noncomputable section
open Finset
open scoped Classical
namespace HM11Outer.FixedSample
open Sample Sample.Law

def CubeZero : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (B : ℝ) (_ : 0 < B)
    (f : X → (X → ℝ) → ℝ),
    (∀ i, ContinuousOn (f i) (Set.Icc 0 (fun _ => B))) →
    (∀ i x, x ∈ Set.Icc 0 (fun _ => B) → x i = 0 → f i x ≤ 0) →
    (∀ i x, x ∈ Set.Icc 0 (fun _ => B) → x i = B → 0 ≤ f i x) →
    ∃ x ∈ Set.Icc 0 (fun _ => B), ∀ i, f i x = 0

variable {I X : Type} [Fintype I] [DecidableEq I]

def incl (θ : I → ℝ) (i : I) := 1 / max 1 (θ i)

omit [Fintype I] [DecidableEq I] in
theorem inclProp (θ : I → ℝ) (i : I) : 0 < incl θ i ∧ incl θ i ≤ 1 := by
  have h : (1:ℝ) ≤ max 1 (θ i) := le_max_left _ _
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le h), one_div_le_one_div_of_le
    (by norm_num) h |>.trans (by norm_num)⟩

def coins (θ : I → ℝ) := toss (incl θ) (inclProp θ)

def pool (A : X → Finset I) (k : ℕ) (s : I → Bool) : Finset (Finset I) :=
  univ.filter fun D => Separated A k D ∧ ∀ i ∈ D, s i = true

def weight (θ : I → ℝ) (D : Finset I) := ∑ i ∈ D, θ i

variable (A : X → Finset I) (k : ℕ)

theorem pool_has (s : I → Bool) : (pool A k s).Nonempty :=
  ⟨∅,mem_filter.mpr ⟨mem_univ _, ⟨∅,by simp,by simp⟩,by simp⟩⟩

theorem pool_single (s : I → Bool) (i : I) (h : s i = true) :
    {i} ∈ pool A k s := by
  refine mem_filter.mpr ⟨mem_univ _,⟨∅,by simp,?_⟩,by simp [h]⟩
  intro j hj l hl hne
  exact (hne ((mem_singleton.mp hj).trans (mem_singleton.mp hl).symm)).elim

def raw (θ : I → ℝ) (s : I → Bool) (D : Finset I) : ℝ :=
  if D ∈ pool A k s then
    ∏ H ∈ pool A k s, max 0 (δ + weight θ D - weight θ H)
  else 0

theorem rawNN (θ : I → ℝ) (s : I → Bool) (D : Finset I) : 0 ≤ raw A k θ s D := by
  unfold raw
  split
  · exact prod_nonneg fun _ _ => le_max_left _ _
  · exact le_rfl

set_option maxRecDepth 4096 in
theorem totalPos (θ : I → ℝ) (s : I → Bool) : 0 < ∑ D, raw A k θ s D := by
  obtain ⟨D,hD,hM⟩ := exists_max_image _ (weight θ) (pool_has A k s)
  refine sum_pos' (fun D _ => rawNN A k θ s D) ⟨D,mem_univ _,?_⟩
  rw [raw, ite_eq_left hD]
  refine prod_pos fun H hH => ?_
  exact lt_max_of_lt_right (sub_pos.mpr ((hM H hH).trans_lt (lt_add_of_pos_left _ dPos)))

def law (θ : I → ℝ) (s : I → Bool) : Law (Finset I) where
  p D := raw A k θ s D / ∑ H, raw A k θ s H
  nn D := div_nonneg (rawNN A k θ s D) (totalPos A k θ s).le
  one := by rw [← sum_div,div_self (totalPos A k θ s).ne']

set_option maxRecDepth 4096 in
theorem supported (θ : I → ℝ) (s : I → Bool) (D : Finset I)
    (hD : 0 < (law A k θ s).p D) :
    D ∈ pool A k s ∧ ∀ H ∈ pool A k s, weight θ H ≤ δ + weight θ D := by
  have hr : raw A k θ s D ≠ 0 := by
    intro h
    change 0 < raw A k θ s D / _ at hD
    rw [h,zero_div] at hD
    exact lt_irrefl _ hD
  unfold raw at hr
  split at hr
  · next hh =>
    refine ⟨hh,?_⟩
    intro H hH
    by_contra! h
    have hz : max 0 (δ + weight θ D - weight θ H) = 0 := max_eq_left (by linarith)
    exact hr (prod_eq_zero hH hz)
  · exact (hr rfl).elim

def rate (θ : I → ℝ) (s : I → Bool) (i : I) :=
  (law A k θ s).E (fun D => if i ∈ D then 1 else 0)

def cond (θ : I → ℝ) (i : I) :=
  (product (coins θ)).E (fun s => rate A k θ (force i true s) i)

omit [Fintype I] [DecidableEq I] in
private theorem weightCont (D : Finset I) : Continuous (fun θ => weight θ D) :=
  continuous_finsetSum D (fun i _ => continuous_apply i)

private theorem rawCont (s : I → Bool) (D : Finset I) :
    Continuous (fun θ => raw A k θ s D) := by
  unfold raw
  by_cases h : D ∈ pool A k s
  · simp only [ite_eq_left h]
    refine continuous_finsetProd _ fun H _ => ?_
    exact continuous_const.max ((continuous_const.add (weightCont D)).sub (weightCont H))
  · simp only [ite_eq_right h]
    exact continuous_const

private theorem rateCont (s : I → Bool) (i : I) :
    Continuous (fun θ => rate A k θ s i) := by
  unfold rate Law.E
  apply continuous_finsetSum
  intro D _
  exact ((rawCont A k s D).div (continuous_finsetSum _ (fun H _ => rawCont A k s H))
    (fun θ => (totalPos A k θ s).ne')).mul continuous_const

private theorem massCont (s : I → Bool) :
    Continuous (fun θ => (product (coins θ)).p s) := by
  unfold product coins toss
  dsimp only
  apply continuous_finsetProd
  intro i _
  have h : Continuous (fun θ : I → ℝ => incl θ i) :=
    (show Continuous (fun _ : I → ℝ => (1:ℝ)) from continuous_const).div
      ((show Continuous (fun _ : I → ℝ => (1:ℝ)) from continuous_const).max (continuous_apply i))
      (fun θ => (zero_lt_one.trans_le (le_max_left _ (θ i))).ne')
  cases hs : s i
  · simp only [Bool.false_eq_true,ite_false]
    exact continuous_const.sub h
  · simpa only [ite_true] using h

theorem condCont (i : I) : Continuous (fun θ => cond A k θ i) := by
  unfold cond Law.E
  exact continuous_finsetSum _ fun s _ => (massCont s).mul (rateCont A k (force i true s) i)

theorem rateEq (θ : I → ℝ) (s : I → Bool) (i : I) :
    rate A k θ s i = ∑ D, if i ∈ D then (law A k θ s).p D else 0 := by
  unfold rate Law.E
  refine sum_congr rfl fun D _ => ?_
  by_cases hi : i ∈ D <;> simp [hi]

theorem rateZero (θ : I → ℝ) (s : I → Bool) (i : I) (h : s i ≠ true) :
    rate A k θ s i = 0 := by
  rw [rateEq]
  apply sum_eq_zero
  intro D _
  split
  · next hi =>
    exact le_antisymm (le_of_not_gt fun hp =>
      h ((mem_filter.mp (supported A k θ s D hp).1).2.2 _ hi)) ((law A k θ s).nn D)
  · rfl

theorem uncond (θ : I → ℝ) (i : I) :
    (product (coins θ)).E (fun s => rate A k θ s i) = incl θ i * cond A k θ i := by
  rw [cond,show incl θ i = (coins θ i).p true from rfl,← forceE (coins θ) i true (fun s => rate A k θ s i)]
  refine Law.cong _ fun s => ?_
  split
  · rfl
  · next h => exact rateZero A k θ s i h

def tariff (θ : I → ℝ) (s : I → Bool) :=
  δ + ∑ j, θ j * rate A k θ s j

theorem upper (θ : I → ℝ) (s : I → Bool) (H : Finset I)
    (hh : H ∈ pool A k s) : weight θ H ≤ tariff A k θ s := by
  let μ := law A k θ s
  have he : μ.E (fun _ => weight θ H) ≤ μ.E (fun D => δ + weight θ D) := by
    refine sum_le_sum fun D _ => ?_
    rcases lt_or_eq_of_le (μ.nn D) with hp | hp
    · exact mul_le_mul_of_nonneg_left ((supported A k θ s D hp).2 H hh) hp.le
    · rw [← hp,zero_mul,zero_mul]
  have hf (D : Finset I) : weight θ D = ∑ j, θ j * (if j ∈ D then 1 else 0) := by
    unfold weight
    simp
  rw [Law.const,Law.add,Law.const] at he
  have hg : μ.E (weight θ) = ∑ j, θ j * rate A k θ s j := by
    change μ.E (fun D => weight θ D) = _
    simp_rw [hf,Law.sumE,Law.scale]
    rfl
  rw [hg] at he
  exact he

private theorem rateLe (θ : I → ℝ) (s : I → Bool) (i : I) : rate A k θ s i ≤ 1 := by
  apply Law.le
  intro D
  split <;> norm_num

omit [Fintype I] [DecidableEq I] in
private theorem unitCharge {θ : I → ℝ} (i : I) :
    θ i * incl θ i ≤ 1 := by
  unfold incl
  have he : (0:ℝ) < max 1 (θ i) := zero_lt_one.trans_le (le_max_left _ _)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ he,one_mul]
  exact le_max_right _ _

def ticket (θ : I → ℝ) (s : I → Bool) := ∑ j, θ j * (if s j then 1 else 0)

private theorem ticket_mean (θ : I → ℝ) :
    (product (coins θ)).E (ticket θ) ≤ Fintype.card I := by
  unfold ticket
  rw [Law.sumE]
  calc
    _ ≤ ∑ _j : I, (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [Law.scale, coordinate (coins θ) j (fun b => if b then (1:ℝ) else 0)]
      have he : (coins θ j).E (fun b => if b then (1:ℝ) else 0) = incl θ j := by
        simp [Law.E,coins,toss]
      rw [he]
      exact unitCharge j
    _ = _ := by simp

private theorem highPoint (θ : I → ℝ) (hθ : ∀ j, 0 ≤ θ j) (i : I) (s : I → Bool) :
    θ i ≤ δ + (θ i * rate A k θ (force i true s) i + ticket θ s) := by
  let t := force i true s
  have ht : t i = true := by simp [t,force]
  have he : θ i ≤ tariff A k θ t := by
    simpa [weight] using upper A k θ t {i} (pool_single A k _ _ ht)
  refine he.trans (add_le_add_right ?_ _)
  have ha : θ i * rate A k θ t i = ∑ j, if j = i then θ j * rate A k θ t j else 0 := by
    simp
  change (∑ j, θ j * rate A k θ t j) ≤ θ i * rate A k θ t i + ticket θ s
  rw [ha,ticket,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · rw [ite_eq_left hj]
    exact le_add_of_nonneg_right (mul_nonneg (hθ _) (by split <;> norm_num))
  rw [ite_eq_right hj,zero_add]
  apply mul_le_mul_of_nonneg_left _ (hθ j)
  by_cases h : s j = true
  · rw [ite_eq_left h]; exact rateLe _ _ _ _ _
  · rw [ite_eq_right h]
    exact (rateZero A k θ t j (by simpa [t,force,hj] using h)).le

variable [Nonempty I]

set_option maxRecDepth 4096 in
private theorem height (θ : I → ℝ) (hθ : ∀ j, 0 ≤ θ j) (i : I)
    (hi : θ i = 4 * Fintype.card I) : δ ≤ cond A k θ i := by
  let μ := product (coins θ)
  have he : θ i ≤ μ.E (fun s => δ + (θ i * rate A k θ (force i true s) i + ticket θ s)) :=
    μ.ge (fun s => highPoint A k θ hθ i s)
  rw [Law.add,Law.const,Law.add,Law.scale] at he
  change θ i ≤ δ + (θ i * cond A k θ i + μ.E (ticket θ)) at he
  have hcard : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hd : δ ≤ 1/4 := by norm_num [δ]
  have hj : μ.E (ticket θ) ≤ Fintype.card I := ticket_mean θ
  by_contra! hn
  have ht : 0 < θ i := by linarith
  have hc := mul_lt_mul_of_pos_left (hn.trans_le hd) ht
  linarith

set_option maxRecDepth 4096 in
theorem stable (zero : CubeZero) :
    ∃ θ : I → ℝ, (∀ i, 0 ≤ θ i) ∧
      (∀ i, δ ≤ cond A k θ i) ∧ (∀ i, θ i ≠ 0 → cond A k θ i = δ) := by
  let B := 4 * (Fintype.card I:ℝ)
  let f (i : I) (θ : I → ℝ) := min (θ i) (cond A k θ i - δ)
  have hc (i : I) : Continuous (f i) :=
    (continuous_apply i).min ((condCont A k i).sub continuous_const)
  have hl (i : I) (x : I → ℝ) (_ : x ∈ Set.Icc 0 (fun _ => B)) (hi : x i = 0) :
      f i x ≤ 0 := (min_le_left _ _).trans hi.le
  have hh (i : I) (x : I → ℝ) (hx : x ∈ Set.Icc 0 (fun _ => B)) (hi : x i = B) :
      0 ≤ f i x := le_min (hx.1 i) (sub_nonneg.mpr (height A k x hx.1 i hi))
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨θ,hθ,h⟩ := zero B hB f (fun i => (hc i).continuousOn) hl hh
  have he (i : I) : δ ≤ cond A k θ i :=
    sub_nonneg.mp ((h i).symm.le.trans (min_le_right _ _))
  refine ⟨θ,hθ.1,he,?_⟩
  intro i hi
  apply le_antisymm _ (he i)
  by_contra! ha
  have hx : 0 < θ i := lt_of_le_of_ne (hθ.1 i) (Ne.symm hi)
  exact ne_of_gt (lt_min hx (sub_pos.mpr ha)) (h i)

omit [Nonempty I] in
private theorem tariffBound (θ : I → ℝ) (hθ : ∀ j, 0 ≤ θ j)
    (s : I → Bool) (H : Finset I) (hH : Separated A k H) :
    (∑ i ∈ H, if s i = true ∧ incl θ i ≠ 1 then 1 / incl θ i else 0) ≤ tariff A k θ s := by
  let D := H.filter fun i => s i = true
  have hp : D ∈ pool A k s := by
    obtain ⟨L,hL,hs⟩ := hH
    refine mem_filter.mpr ⟨mem_univ _,⟨L,hL,?_⟩,fun i hi => (mem_filter.mp hi).2⟩
    exact fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  refine le_trans ?_ (upper A k θ s D hp)
  unfold weight D
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : s i = true
  · rw [ite_eq_left hi]
    by_cases h : incl θ i = 1
    · rw [ite_eq_right (by simp [h])]
      exact hθ i
    rw [ite_eq_left ⟨hi,h⟩]
    have hh : 1 < θ i := by
      by_contra! hg
      exact h (by simp [incl,max_eq_left hg])
    simp [incl,max_eq_right hh.le]
  · simp [hi]


set_option maxRecDepth 4096 in
private theorem tariffAvg (θ : I → ℝ) (hcond : ∀ i, θ i ≠ 0 → cond A k θ i = δ) :
    (product (coins θ)).E (tariff A k θ) ≤ 2 * δ * Fintype.card I := by
  unfold tariff
  rw [Law.add,Law.const,Law.sumE]
  have hh : (∑ j, (product (coins θ)).E (fun s => θ j * rate A k θ s j)) ≤ ∑ _j : I, δ := by
    refine sum_le_sum fun j _ => ?_
    rw [Law.scale,uncond]
    by_cases h : θ j = 0
    · rw [h,zero_mul]
      exact dPos.le
    rw [hcond j h,← mul_assoc]
    exact mul_le_of_le_one_left dPos.le (unitCharge j)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hcard : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  linarith [mul_le_mul_of_nonneg_left hcard dPos.le]

set_option maxRecDepth 4096 in
theorem portSample (zero : CubeZero) : PortSample := by
  intro J Z fJ dJ fZ dZ nJ nZ U b _ _
  let l := 4096*b
  obtain ⟨θ,hθ,hl,hh⟩ := stable U l zero
  refine ⟨incl θ,fun s => (law U l θ s).p,tariff U l θ,inclProp θ,
    fun s => (law U l θ s).nn,fun s => (law U l θ s).one,?_,?_,
    tariffBound U l θ hθ,tariffAvg U l θ hh⟩
  · exact fun s D hD => (mem_filter.mp (supported U l θ s D hD).1).2
  intro i
  calc
    δ * incl θ i ≤ incl θ i * cond U l θ i := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hl i) (inclProp θ i).1.le
    _ = (product (coins θ)).E (fun s => rate U l θ s i) := (uncond U l θ i).symm
    _ = _ := by
      unfold Law.E
      simp_rw [rateEq]
      rfl

end HM11Outer.FixedSample
end

noncomputable section
open Finset
open scoped Classical
namespace HM11Outer

variable {N b t : ℕ} {X : Type} [DecidableEq X]

private theorem firstPart {s : Finset (Fin N)} (ht : t ≤ s.card) :
    ∃ V : Finset (Fin N), V ⊆ s ∧ V.card = t ∧
      ∀ i ∈ V, ∀ j ∈ s, j < i → j ∈ V := by
  induction t generalizing s with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    have hs : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' hs
    have ha : a ∈ s := s.min'_mem hs
    have hle : ∀ j ∈ s, a ≤ j := fun j hj => s.min'_le j hj
    have he : k ≤ (s.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨V, hV, hc, hp⟩ := ih he
    have hn : a ∉ V := fun h => (mem_erase.mp (hV h)).1 rfl
    refine ⟨insert a V, insert_subset ha (hV.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, hc]
    · intro i hi j hj hji
      rcases mem_insert.mp hi with rfl | hi
      · exact False.elim ((not_lt_of_ge (hle _ hj)) hji)
      by_cases h : j = a
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (hp i hi j (mem_erase.mpr ⟨h,hj⟩) hji))

def live (A : X → Finset (Fin N)) (B : Finset X) :=
  univ.filter fun i => ∀ x ∈ B, i ∉ A x

def full (A : X → Finset (Fin N)) (t : ℕ) :=
  ∀ V : Finset (Fin N), V.card ≤ t → ∀ T : Fin N → Prop,
    ∃ x, ∀ j ∈ V, j ∈ A x ↔ ¬ T j

def ports (A : X → Finset (Fin N)) (K : Finset X) (W : Finset (Fin N)) (k : ℕ) :=
  ∀ T : Fin N → Prop, ∃ L : Finset X, L.card ≤ k ∧
    ∀ i ∈ W, T i → ∀ j < i, ¬ T j → ∃ x ∈ K ∪ L, j ∈ A x ∧ i ∉ A x

omit [DecidableEq X] in
private theorem live_mono {A : X → Finset (Fin N)} {B K : Finset X} (h : B ⊆ K) :
    live A K ⊆ live A B := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, fun x hx => (mem_filter.mp hi).2 _ (h hx)⟩

private theorem add_hits (A : X → Finset (Fin N)) (K : Finset X) (x : X) :
    live A (insert x K) = live A K \ A x := by
  ext i
  simp [live, and_comm]

private theorem blocks (A : X → Finset (Fin N)) (hf : full A t) (B : Finset X) (k : ℕ) :
    (∃ K : Finset X, K.card ≤ B.card + k ∧ live A K = ∅) ∨
    ∃ (K : Finset X) (W : Finset (Fin N)), K.card ≤ B.card + k ∧ B ⊆ K ∧
      W.card = k*t ∧ W ⊆ live A B ∧ Disjoint W (live A K) ∧ ports A K W k := by
  induction k with
  | zero =>
    right
    exact ⟨B, ∅, by simp, Subset.rfl, by simp, empty_subset _, by simp,
      fun T => ⟨∅, by simp, by simp⟩⟩
  | succ k ih =>
    rcases ih with ⟨K,hK,hh⟩ | ⟨K,W,hK,hBK,hW,hWB,hd,hp⟩
    · exact .inl ⟨K, by omega, hh⟩
    by_cases small : (live A K).card ≤ t
    · obtain ⟨x,hx⟩ := hf _ small (fun _ => False)
      have hcard := card_insert_le x K
      refine .inl ⟨insert x K, by omega, ?_⟩
      rw [add_hits, sdiff_eq_empty_iff_subset]
      exact fun j hj => (hx _ hj).mpr (fun h => h)
    obtain ⟨V,hV,hc,hfirst⟩ := firstPart (le_of_not_ge small)
    obtain ⟨x,hx⟩ := hf V hc.le (fun _ => False)
    have hhit : V ⊆ A x := fun j hj => (hx _ hj).mpr (fun h => h)
    have hcard := card_insert_le x K
    refine .inr ⟨insert x K, W ∪ V, by omega, hBK.trans (subset_insert _ _), ?_,
      union_subset hWB (hV.trans (live_mono hBK)), ?_, ?_⟩
    · rw [card_union_of_disjoint (hd.mono_right hV), hW, hc, Nat.succ_mul]
    · rw [add_hits]
      apply disjoint_left.mpr
      intro i hi hj
      rcases mem_union.mp hi with h | h
      · exact disjoint_left.mp hd h (mem_sdiff.mp hj).1
      · exact (mem_sdiff.mp hj).2 (hhit h)
    · intro T
      obtain ⟨L,hL,hg⟩ := hp T
      obtain ⟨y,hy⟩ := hf V hc.le T
      refine ⟨insert y L, (card_insert_le _ _).trans (by omega), ?_⟩
      intro i hi hti j hji htj
      rcases mem_union.mp hi with hw | hv
      · obtain ⟨a,ha,hja,hia⟩ := hg i hw hti j hji htj
        exact ⟨a, union_subset_union (subset_insert _ _) (subset_insert _ _) ha, hja, hia⟩
      by_cases hj : j ∈ live A K
      · exact ⟨y, mem_union_right _ (mem_insert_self _ _), (hy _ (hfirst i hv j hj hji)).mpr htj,
          fun h => (hy _ hv).mp h hti⟩
      · have h' : ¬ ∀ a ∈ K, j ∉ A a := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
        push Not at h'
        obtain ⟨a,ha,hja⟩ := h'
        exact ⟨a, mem_union_left _ (mem_insert_of_mem ha), hja, (mem_filter.mp (hV hv)).2 a ha⟩

variable [Fintype X]

private theorem sparseBlocks (A : X → Finset (Fin N)) (hf : full A t)
    (hp : 0 < b*t) (hn : N ≤ b*b*t) :
    (∃ K : Finset X, K.card ≤ 11*b ∧ live A K = ∅) ∨
    ∃ (K : Finset X) (W : Finset (Fin N)), K.card ≤ 11*b ∧ W.Nonempty ∧
      (∀ x, 10 * (W ∩ A x).card ≤ W.card) ∧ ports A K W b := by
  let cost (D : Finset X) := D.card * (b*t) + 10 * (live A D).card
  obtain ⟨B,_,hB⟩ := exists_min_image (univ : Finset (Finset X)) cost univ_nonempty
  have hc : B.card ≤ 10*b := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      B.card * (b*t) ≤ cost B := Nat.le_add_right _ _
      _ ≤ cost ∅ := hB _ (mem_univ _)
      _ = 10*N := by simp [cost, live]
      _ ≤ 10*(b*b*t) := Nat.mul_le_mul_left _ hn
      _ = 10*b*(b*t) := by ring
  rcases blocks A hf B b with ⟨K,hK,he⟩ | ⟨K,W,hK,_,hw,hs,_,hg⟩
  · exact .inl ⟨K,by omega,he⟩
  refine .inr ⟨K,W,by omega,card_pos.mp (by omega),?_,hg⟩
  intro x
  have ha : (W ∩ A x).card + (live A (insert x B)).card ≤ (live A B).card := by
    rw [add_hits]
    have hd : Disjoint (W ∩ A x) (live A B \ A x) :=
      disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (inter_subset_left.trans hs) sdiff_subset)
  have hj := hB (insert x B) (mem_univ _)
  have hi := Nat.mul_le_mul_right (b*t) (card_insert_le x B)
  rw [Nat.add_mul, one_mul] at hi
  unfold cost at hj
  omega

def Ready (A : X → Finset (Fin N)) (L : Finset X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → Fin N),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ x, (∑ i, if f i ∈ A x then p i else 0) ≤ 1/2) ∧
    (∀ i, ∀ j < f i, ∃ x ∈ L, j ∈ A x ∧ f i ∉ A x)

private theorem fromPort {B C : ℕ} [Nonempty X] (port : Port B C)
    (hb : 1 ≤ b) (hn : N ≤ 2^b) (A : X → Finset (Fin N))
    (K : Finset X) (W : Finset (Fin N)) (hw : W.Nonempty)
    (hs : ∀ x, 10 * (W ∩ A x).card ≤ W.card) (hg : ports A K W b) :
    ∃ L : Finset X, L.card ≤ K.card + B*((C+1)*b) ∧ Ready A L := by
  have : Nonempty ↥W := hw.to_subtype
  let E : X → Finset ↥W := fun x => univ.filter fun i => i.val ∈ A x
  have hE (x : X) : 10*(E x).card ≤ Fintype.card ↥W := by
    rw [Fintype.card_coe]
    have he : (E x).card ≤ (W ∩ A x).card := by
      apply card_le_card_of_injOn (fun i : ↥W => i.val)
      · intro i hi
        exact mem_inter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
      · exact fun _ _ _ _ h => Subtype.ext h
    exact (Nat.mul_le_mul_left _ he).trans (hs x)
  have hn' : Fintype.card ↥W ≤ 2^b := by
    rw [Fintype.card_coe]
    exact (card_le_univ W).trans (by simpa using hn)
  obtain ⟨S,w,H,M,hpos,hsum,herr,hcover,hsize,hsep⟩ := port ↥W X E b hb hn' hE
  let T (a : Fin B) (j : Fin N) := ∃ hj : j ∈ W, (⟨j,hj⟩ : ↥W) ∈ H a
  choose L hL hport using fun a => hg (T a)
  let D := univ.biUnion fun a => M a ∪ L a
  have hd : D.card ≤ B*((C+1)*b) := by
    calc
      _ ≤ ∑ a, (M a ∪ L a).card := card_biUnion_le
      _ ≤ ∑ _a : Fin B, (C+1)*b := by
        refine sum_le_sum fun a _ => (card_union_le _ _).trans ?_
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add (hsize a) (hL a)
      _ = _ := by simp
  refine ⟨K ∪ D, (card_union_le _ _).trans (by omega), ↥S, inferInstance,
    fun i => w i.val, fun i => i.val.val, fun i => hpos _ i.property, ?_, ?_, ?_⟩
  · exact (sum_subtype S (fun _ => Iff.rfl) w).symm.trans hsum
  · intro x
    have he := herr x
    rw [sum_subtype S (fun _ => Iff.rfl)] at he
    simpa only [E, mem_filter, mem_univ, true_and] using he
  · intro i j hji
    obtain ⟨a,hai⟩ := hcover _ i.property
    by_cases ht : T a j
    · obtain ⟨hj,haj⟩ := ht
      have hne : (⟨j,hj⟩ : ↥W) ≠ i.val := fun h => (ne_of_lt hji) (congrArg Subtype.val h)
      obtain ⟨x,hx,hjx,hix⟩ := hsep a _ haj _ hai hne
      refine ⟨x, mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_union_left _ hx⟩),
        (mem_filter.mp hjx).2, ?_⟩
      exact fun h => hix (mem_filter.mpr ⟨mem_univ _,h⟩)
    · obtain ⟨x,hx,hjx,hix⟩ := hport a _ i.val.property ⟨_,hai⟩ j hji ht
      refine ⟨x,?_,hjx,hix⟩
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_union_right _ h⟩)

def Hit (u : X → Fin N → Fin 3) (z x : X) :=
  univ.filter (fun i => u x i ≠ u z i)

def Err (u : X → Fin N → Fin 3) (k : ℕ) :=
  if h : k / 3 < N then univ.filter (fun x => (u x ⟨k/3,h⟩).val ≠ (k+2) % 3)
  else ∅

def Read (u : X → Fin N → Fin 3) (U : Finset X) (r : ℕ) :=
  r ∈ range (3*N+1) ∧ Disjoint U (Err u r) ∧
    ∀ k ∈ range (3*N+1), k < r → ¬ Disjoint U (Err u k)

def Wins (u : X → Fin N → Fin 3) (K : Finset X) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (U : I → Finset X) (r : I → ℕ),
    (∀ i, U i ⊆ K ∧ Read u (U i) (r i)) ∧
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    ∀ x, (∑ i, if x ∈ Err u (r i) then p i else 0) ≤ 1/2

omit [DecidableEq X] in
private theorem prior (u : X → Fin N → Fin 3) (z : X) (U : Finset X)
    (hz : z ∈ U) {k : ℕ} (h : k/3 < N)
    (hx : ∃ x ∈ U, (⟨k/3,h⟩ : Fin N) ∈ Hit u z x) :
    ¬ Disjoint U (Err u k) := by
  rw [Err, dite_eq_left h]
  obtain ⟨x,hx,hd⟩ := hx
  intro he
  have hsame (a : X) (ha : a ∈ U) : (u a ⟨k/3,h⟩).val = (k+2) % 3 := by
    by_contra hh
    exact disjoint_left.mp he ha (mem_filter.mpr ⟨mem_univ _,hh⟩)
  exact (mem_filter.mp hd).2 (Fin.ext ((hsame _ hx).trans (hsame _ hz).symm))

private theorem endWins (u : X → Fin N → Fin 3) (z : X) (K : Finset X)
    (he : live (Hit u z) K = ∅) : Wins u (insert z K) := by
  have hempty : Err u (3*N) = ∅ := by rw [Err, dite_eq_right (by omega)]
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => insert z K, fun _ => 3*N,
    ?_, by simp, by simp, ?_⟩
  · intro i
    refine ⟨Subset.rfl, by simp, by rw [hempty]; simp, ?_⟩
    intro k _ hk
    change k < 3*N at hk
    have h : k/3 < N := by omega
    apply prior u z _ (mem_insert_self _ _) h
    have hn : ¬ ∀ x ∈ K, (⟨k/3,h⟩ : Fin N) ∉ Hit u z x := by
      intro ht
      have hm : (⟨k/3,h⟩ : Fin N) ∈ live (Hit u z) K := by
        simp only [live,mem_filter,mem_univ,true_and]
        exact ht
      rw [he] at hm
      exact notMem_empty _ hm
    push Not at hn
    obtain ⟨x,hx,hj⟩ := hn
    exact ⟨x,mem_insert_of_mem hx,hj⟩
  · intro x
    norm_num [hempty]

private theorem readyWins (u : X → Fin N → Fin 3) (z : X) (K : Finset X)
    (hw : Ready (Hit u z) K) : Wins u (insert z K) := by
  obtain ⟨I,fI,p,f,hp,hs,he,hr⟩ := hw
  let U (i : I) := insert z (K.filter fun x => f i ∉ Hit u z x)
  let r (i : I) := 3 * (f i).val + ((u z (f i)).val + 1) % 3
  have hdiv (i : I) : r i / 3 = (f i).val := by unfold r; omega
  have hrem (i : I) : (r i + 2) % 3 = (u z (f i)).val := by
    have hh := (u z (f i)).isLt
    unfold r
    omega
  have herr (i : I) (x : X) : x ∈ Err u (r i) ↔ f i ∈ Hit u z x := by
    have h : r i / 3 < N := (hdiv i).trans_lt (f i).isLt
    have hj : (⟨r i / 3,h⟩ : Fin N) = f i := Fin.ext (hdiv i)
    rw [Err, dite_eq_left h]
    simp [Hit,hj,hrem,Fin.val_inj]
  refine ⟨I,fI,p,U,r,?_,hp,hs,?_⟩
  · intro i
    have hi := (f i).isLt
    refine ⟨insert_subset_insert z (filter_subset _ _), mem_range.mpr (by unfold r; omega),
      disjoint_left.mpr ?_, ?_⟩
    · intro x hx h
      rw [herr] at h
      rcases mem_insert.mp hx with rfl | hK
      · exact (mem_filter.mp h).2 rfl
      · exact (mem_filter.mp hK).2 h
    · intro k _ hk
      have hdk := hdiv i
      have hj : k/3 < N := by omega
      have hz : z ∈ U i := mem_insert_self _ _
      by_cases h : k/3 < (f i).val
      · obtain ⟨x,hx,hj',hi'⟩ := hr i ⟨k/3,hj⟩ h
        exact prior u z _ hz hj ⟨x,mem_insert_of_mem (mem_filter.mpr ⟨hx,hi'⟩),hj'⟩
      · have hj' : (⟨k/3,hj⟩ : Fin N) = f i := Fin.ext (show k/3 = (f i).val by omega)
        intro hd
        rw [Err,dite_eq_left hj] at hd
        apply disjoint_left.mp hd hz
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [hj']
        have hi' := hrem i
        omega
  · intro x
    simpa only [herr] using he x

theorem assemble {B C : ℕ} (port : Port B C)
    (hN : 2 ≤ N) (hb : b = Nat.clog 2 N) (ht : t = (N+b*b-1)/(b*b))
    (u : X → Fin N → Fin 3)
    (hproj : ∀ S : Finset (Fin N), S.card ≤ t → ∀ v : Fin N → Fin 3,
      ∃ x, ∀ j ∈ S, u x j = v j) :
    ∃ K : Finset X, K.card ≤ (12 + B*(C+1))*b ∧ Wins u K := by
  have hb' : 1 ≤ b := hb.symm ▸ Nat.clog_pos (by decide : 1 < 2) hN
  have hn : N ≤ 2^b := by rw [hb]; exact Nat.le_pow_clog (by decide) N
  have hbb : 0 < b*b := Nat.mul_pos hb' hb'
  have hn' : N ≤ b*b*t := by
    have hd := Nat.div_add_mod (N+b*b-1) (b*b)
    have hm := Nat.mod_lt (N+b*b-1) hbb
    rw [← ht] at hd
    omega
  have ht' : 0 < t := by
    by_contra! he
    have hzero : t = 0 := by omega
    rw [hzero, Nat.mul_zero] at hn'
    omega
  obtain ⟨z,_⟩ := hproj ∅ (by simp) (fun _ => 0)
  have : Nonempty X := ⟨z⟩
  have hf : full (Hit u z) t := by
    intro V hv T
    let v (j : Fin N) := if T j then u z j else if u z j = 0 then (1 : Fin 3) else 0
    obtain ⟨x,hx⟩ := hproj V hv v
    refine ⟨x,fun j hj => ?_⟩
    by_cases h : T j
    · simp [Hit,hx j hj,v,h]
    · by_cases h0 : u z j = 0
      · simp [Hit,hx j hj,v,h,h0]
      · simp [Hit,hx j hj,v,h,h0,Ne.symm h0]
  rcases sparseBlocks (Hit u z) hf (Nat.mul_pos hb' ht') hn' with
      ⟨K,hK,he⟩ | ⟨K,W,hK,hnw,hs,hg⟩
  · refine ⟨insert z K,?_,endWins u z K he⟩
    have hi := card_insert_le z K
    rw [Nat.add_mul]
    omega
  obtain ⟨L,hL,hready⟩ := fromPort port hb' hn (Hit u z) K W hnw hs hg
  refine ⟨insert z L,?_,readyWins u z L hready⟩
  have hi := card_insert_le z L
  rw [Nat.add_mul,Nat.mul_assoc B]
  omega

theorem conclude {B C : ℕ} (port : Port B C) : (by
  classical
  let _valid (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) :=
    ∃ z ∈ R, E z = ∅
  let read (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (U : Finset X) (i : ℕ) :=
    i ∈ R ∧ Disjoint U (E i) ∧ ∀ j ∈ R, j < i → ¬ Disjoint U (E j)
  let win (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (K : Finset X) (strict : Bool) :=
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, let e := ∑ i, if x ∈ E (r i) then w i else 0
               if strict then e < 1/2 else e ≤ 1/2
  exact ∃ c : ℕ, ∀ N : ℕ, 2 ≤ N →
    let b := Nat.clog 2 N
    let t := (N+b*b-1)/(b*b)
    ∀ (X : Type) [Fintype X] (u : X → Fin N → Fin 3),
      (∀ S : Finset (Fin N), S.card ≤ t → ∀ v : Fin N → Fin 3, ∃ x, ∀ j ∈ S, u x j = v j) →
      let E := fun i : ℕ => if h : i / 3 < N then
          Finset.univ.filter (fun x : X => (u x ⟨i/3,h⟩).val ≠ (i+2) % 3)
        else ∅
      ∃ K : Finset X, K.card ≤ c*b ∧ win X (Finset.range (3*N+1)) E K false) := by
  classical
  refine ⟨12 + B*(C+1),?_⟩
  intro n hn b' t' Y iY u hu
  exact assemble port hn (show b' = _ from rfl) (show t' = _ from rfl) u hu

end HM11Outer
end

namespace HM11Outer

theorem byCube (zero : FixedSample.CubeZero) : (by
  classical
  let _valid (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) :=
    ∃ z ∈ R, E z = ∅
  let read (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (U : Finset X) (i : ℕ) :=
    i ∈ R ∧ Disjoint U (E i) ∧ ∀ j ∈ R, j < i → ¬ Disjoint U (E j)
  let win (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (K : Finset X) (strict : Bool) :=
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, let e := ∑ i, if x ∈ E (r i) then w i else 0
               if strict then e < 1/2 else e ≤ 1/2
  exact ∃ c : ℕ, ∀ N : ℕ, 2 ≤ N →
    let b := Nat.clog 2 N
    let t := (N+b*b-1)/(b*b)
    ∀ (X : Type) [Fintype X] (u : X → Fin N → Fin 3),
      (∀ S : Finset (Fin N), S.card ≤ t → ∀ v : Fin N → Fin 3, ∃ x, ∀ j ∈ S, u x j = v j) →
      let E := fun i : ℕ => if h : i / 3 < N then
          Finset.univ.filter (fun x : X => (u x ⟨i/3,h⟩).val ≠ (i+2) % 3)
        else ∅
      ∃ K : Finset X, K.card ≤ c*b ∧ win X (Finset.range (3*N+1)) E K false) := by
  exact conclude (Sample.toPort Rademacher.portRad (FixedSample.portSample zero))

end HM11Outer
end

theorem Conjectures.SampleCompression.NearCompleteTernaryProjections : (by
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
  exact ∃ c : ℕ, ∀ N : ℕ, 2 ≤ N →
    let b := Nat.clog 2 N
    let t := (N+b*b-1)/(b*b)
    ∀ (X : Type) [Fintype X] (u : X → Fin N → Fin 3),
      (∀ S : Finset (Fin N), S.card ≤ t → ∀ v : Fin N → Fin 3, ∃ x, ∀ j ∈ S, u x j = v j) →
      let E := fun i : ℕ => if h : i / 3 < N then
          Finset.univ.filter (fun x : X => (u x ⟨i/3,h⟩).val ≠ (i+2) % 3)
        else ∅
      ∃ K : Finset X, K.card ≤ c*b ∧ win X (Finset.range (3*N+1)) E K false) := by
  exact HM11Outer.byCube (@Anchors.Cube.zero)
