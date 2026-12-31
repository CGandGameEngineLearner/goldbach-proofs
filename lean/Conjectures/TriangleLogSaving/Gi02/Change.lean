import Conjectures.TriangleLogSaving.Gi02.Base

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PhaseWin

open scoped Topology

open DR
variable {x : ℕ} {s : ℕ → Finset (ℕ × ℕ)} {D : Finset ℕ} {C : ℝ}
def narrow (x : ℕ) (C : ℝ) : Prop :=
  ∀ l u : ℕ, u ≤ 2*x → u ≤ l+4*wh x →
      (((Icc l u).filter Nat.Prime).card:ℝ)*log x ≤ C*wh x

def pause (x : ℕ) (D : Finset ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ n ∈ D, b n ∈ Ico x (2*x) ∧ Even (b n) ∧ n ≤ b n + wh x ∧ b n ≤ n + wh x

private def edge (D : Finset ℕ) (x m j : ℕ) :=
  D.filter fun n => n ≤ j + wh x ∧ j ≤ n + wh x ∧ (n-m).Prime

private theorem edgeP (h : narrow x C) (hD : D ⊆ Ico x (2*x)) (m j : ℕ) :
    ((edge D x m j).card:ℝ)*log x ≤ C*wh x := by
  let l := j-m-wh x
  let u := min (2*x) (j+wh x-m)
  have hn (n : ℕ) (hn : n ∈ edge D x m j) :
      m ≤ n ∧ n-m ∈ (Icc l u).filter Nat.Prime := by
    obtain ⟨hn,ha,hb,hc⟩ := mem_filter.mp hn
    have := (mem_Ico.mp (hD hn)).2
    have := hc.pos
    refine ⟨by omega,mem_filter.mpr ⟨mem_Icc.mpr ?_,hc⟩⟩
    unfold l u
    omega
  have hs : (edge D x m j).card ≤ ((Icc l u).filter Nat.Prime).card := by
    refine card_le_card_of_injOn (fun n => n-m) (fun n ha => (hn n ha).2) ?_
    intro n h1 a h2 he
    have := (hn n h1).1
    have := (hn a h2).1
    dsimp only at he
    omega
  have hl : 0 ≤ log x := Real.log_natCast_nonneg x
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hl).trans
    (h l u (min_le_left _ _) (by unfold l u; omega))

private def diff (s : ℕ → Finset (ℕ × ℕ)) (b : ℕ → ℕ) (n : ℕ) (z : ℕ × ℕ) :=
  (¬(z ∈ s n ↔ z ∈ s (b n))) ∧ (n-z.1*z.2).Prime

private theorem two (h : narrow x C) (hc : 0 < C) (hD : D ⊆ Ico x (2*x))
    (hs : order x s) {b : ℕ → ℕ} (hb : pause x D b) (z : ℕ × ℕ) :
    ((D.filter fun n => diff s b n z).card:ℝ)*log x ≤ 2*C*wh x := by
  let I := (Ico x (2*x)).filter (fun n => z ∈ s n)
  by_cases hi : I.Nonempty
  · let l := I.min' hi
    let u := I.max' hi
    have h1 : l ∈ Ico x (2*x) ∧ z ∈ s l := mem_filter.mp (min'_mem I hi)
    have h2 : u ∈ Ico x (2*x) ∧ z ∈ s u := mem_filter.mp (max'_mem I hi)
    have hh {n} (hn : n ∈ Ico x (2*x)) : z ∈ s n ↔ l ≤ n ∧ n ≤ u := by
      refine ⟨fun hk => ⟨min'_le _ _ (mem_filter.mpr ⟨hn,hk⟩),le_max' _ _ (mem_filter.mpr ⟨hn,hk⟩)⟩,
        fun hk => hs.2 z l h1.1 u h2.1 n hk.1 hk.2 h1.2 h2.2⟩
    let m := z.1*z.2
    have sub : (D.filter fun n => diff s b n z) ⊆ edge D x m l ∪ edge D x m u := by
      intro n hn
      obtain ⟨hn,hh',hp⟩ := mem_filter.mp hn
      obtain ⟨hbn,_,ha,hd⟩ := hb n hn
      rw [hh (hD hn),hh hbn] at hh'
      have : (n ≤ l + wh x ∧ l ≤ n + wh x) ∨ (n ≤ u + wh x ∧ u ≤ n + wh x) := by omega
      exact mem_union.mpr (this.imp (fun r => mem_filter.mpr ⟨hn,r.1,r.2,hp⟩)
        (fun r => mem_filter.mpr ⟨hn,r.1,r.2,hp⟩))
    have h0 : 0 ≤ log x := Real.log_natCast_nonneg x
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card sub).trans (card_union_le _ _))) h0).trans ?_
    rw [Nat.cast_add]
    linarith only [edgeP h hD m l,edgeP h hD m u]
  · have hn : (D.filter fun n => diff s b n z) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hn,he,_⟩ := mem_filter.mp hn
      exact he ⟨fun h1 => (hi ⟨_,mem_filter.mpr ⟨hD hn,h1⟩⟩).elim,
        fun h1 => (hi ⟨_,mem_filter.mpr ⟨(hb n hn).1,h1⟩⟩).elim⟩
    rw [hn,card_empty,Nat.cast_zero,zero_mul]
    positivity


private theorem gateSub {U S : Finset (ℕ × ℕ)} (h : S ⊆ U) (n : ℕ) (a : ℝ) :
    mass (gate S n) a = ∑ z ∈ U, if z ∈ S ∧ (n-z.1*z.2).Prime then
        e (a*(z.1*z.2:ℕ)) else 0 := by
  rw [← sum_filter]
  unfold mass
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [gate,mem_filter]
  exact ⟨fun hx => ⟨h hx.1,hx⟩,And.right⟩

theorem varying (h : narrow x C) (hc : 0 < C) (hD : D ⊆ Ico x (2*x))
    (hs : order x s) {b : ℕ → ℕ} (hb : pause x D b) (a : ℕ → ℝ) (U : Finset (ℕ × ℕ))
    (hU : ∀ n ∈ Ico x (2*x), s n ⊆ U) :
    (∑ n ∈ D, ‖mass (gate (s n) n) (a n) - mass (gate (s (b n)) n) (a n)‖)*log x ≤
      U.card*(2*C*wh x) := by
  have aux (n : ℕ) (hn : n ∈ D) :
      ‖mass (gate (s n) n) (a n) - mass (gate (s (b n)) n) (a n)‖ ≤
      ∑ z ∈ U, if diff s b n z then (1:ℝ) else 0 := by
    rw [gateSub (hU n (hD hn)),gateSub (hU (b n) (hb n hn).1),← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
    by_cases h1 : z ∈ s n <;> by_cases h2 : z ∈ s (b n) <;>
      by_cases h3 : (n-z.1*z.2).Prime <;> simp [h1,h2,h3,diff,norm_e]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum aux) (log_natCast_nonneg x)).trans
  rw [sum_comm, sum_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact two h hc hD hs hb z

end PhaseWin
