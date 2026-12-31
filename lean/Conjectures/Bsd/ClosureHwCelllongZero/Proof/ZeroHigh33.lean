import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroPrime33
noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open Filter Topology MeasureTheory Finset Real
open GaussianFoundations.Zeros
open Conjectures.Bsd.SeedEc (Env)
open Conjectures.Bsd.SeedTests.Window hiding weight

def higher : Set ℕ := {k | ∃ p j : ℕ, p.Prime ∧ p^(j+3) = k}
def highPart := higher.indicator nWeight
lemma highPart_nonneg (k : ℕ) : 0 ≤ highPart k :=
  Set.indicator_nonneg (fun i _ => nWeight_nonneg i) k

private lemma high_geometric {p : ℕ} (hp : p.Prime) (j : ℕ) :
    nWeight (p^(j+3)) ≤ (4*(p:ℝ)^(-(5/4:ℝ))) * (exp (-log 2 / 2))^j := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hlog : log 2 ≤ log p := log_le_log (by norm_num) hp'
  have hb : log p ≤ 4*exp (log p / 4) := by
    linarith [Real.add_one_le_exp (log p / 4)]
  rw [nWeight,ArithmeticFunction.vonMangoldt_apply_pow (by omega : j+3 ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.cast_pow,Real.log_pow,
    Real.rpow_def_of_pos hp0,← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) j)]

lemma highPart_summable : Summable highPart := by
  have hf : Summable (fun p : ℕ => 4*(p:ℝ)^(-(5/4:ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(5/4:ℝ) < -1)).mul_left 4
  have hg : Summable (fun j : ℕ => (exp (-log 2/2))^j) := by
    apply summable_geometric_of_lt_one (exp_pos _).le
    rw [exp_lt_one_iff]
    linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  have hh := hf.mul_of_nonneg hg (fun i => by positivity) (fun j => by positivity)
  have ex (k : higher) : ∃ p j : ℕ, p.Prime ∧ p^(j+3) = k.val := k.property
  choose p j hp he using ex
  have hinj : Function.Injective (fun k : higher => (p k,j k)) := by
    intro a b h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Subtype.ext (by rw [← he a,← he b,h1,h2])
  unfold highPart
  apply (summable_subtype_iff_indicator (s := higher)).mp
  refine Summable.of_nonneg_of_le (fun k : higher => nWeight_nonneg k.val) ?_ (hh.comp_injective hinj)
  intro k
  exact (congrArg nWeight (he k).symm).le.trans (high_geometric (hp k) (j k))

def highWindow (d : ℝ) (k : ℕ) := if |d-log k| ≤ 1 then highPart k else 0
lemma highWindow_nonneg (d : ℝ) (k : ℕ) : 0 ≤ highWindow d k := by
  unfold highWindow
  split
  · exact highPart_nonneg _
  · exact le_rfl

lemma highWindow_summable (d : ℝ) : Summable (highWindow d) := by
  refine Summable.of_nonneg_of_le (highWindow_nonneg d) ?_ highPart_summable
  intro k
  unfold highWindow
  split
  · exact le_rfl
  · exact highPart_nonneg _

def Covered (S : Set Nat.Primes) (d : ℝ) :=
  ∀ q : PPIdx, |d-Conjectures.Bsd.SeedTests.Window.shift q| ≤ 1 → q.1 ∈ S

private lemma other_high {S : Set Nat.Primes} {d : ℝ} (cov : Covered S d)
    {k : ℕ} (hk : k ∈ other S d) (hk' : |d-log k| ≤ 1) :
    nWeight k = highPart k := by
  by_cases hm : k ∈ higher
  · exact (Set.indicator_of_mem hm nWeight).symm
  rw [highPart,Set.indicator_of_notMem hm,nWeight]
  suffices ¬IsPrimePow k by rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr this,zero_mul]
  intro h
  obtain ⟨p,j,hp,hj,he⟩ := (isPrimePow_nat_iff k).mp h
  have hj' : j ≤ 2 := by
    by_contra! h'
    exact hm ⟨p,j-3,hp,by rw [Nat.sub_add_cancel (by omega : 3 ≤ j),he]⟩
  let q : PPIdx := (⟨p,hp⟩,decide (j = 2))
  have hq : qNum q = k := by
    have hpow : ppow q = j := by
      have h : j = 1 ∨ j = 2 := by omega
      rcases h with h|h <;> simp [q,ppow,h]
    rw [qNum,hpow]
    exact he
  have ha : |d-Conjectures.Bsd.SeedTests.Window.shift q| ≤ 1 := by rw [← shift_log,hq]; exact hk'
  apply (mem_sdiff.mp hk).2
  rw [labels,Finset.mem_map]
  refine ⟨q,?_,hq⟩
  rw [patch,Set.Finite.mem_toFinset]
  exact ⟨cov q ha,ha⟩

theorem other_bound {e : Env} (H : Family e) {n : ℕ} (hn : Odd n)
    {S : Set Nat.Primes} {d V : ℝ} (cov : Covered S d) (hv : 0 ≤ V)
    (g : ℝ → ℝ) (supp : ∀ x, 1 < |d-x| → g x = 0) (bound : ∀ x, |g x| ≤ V) :
    |∑ k ∈ other S d, Atom H n g k| ≤ V*((n:ℝ)+1)*∑' k, highWindow d k := by
  have hsum := (highWindow_summable d).mul_left (V*((n:ℝ)+1))
  rw [← tsum_mul_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (hsum.sum_le_tsum _ (fun k _ => mul_nonneg (by positivity) (highWindow_nonneg d k))))
  intro k hk
  by_cases hs : |d-log k| ≤ 1
  · refine (atom_bound H hn g k).trans ?_
    rw [other_high cov hk hs,highWindow,ite_eq_left hs]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound _) (highPart_nonneg k))
      (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq (by ring)
  · simp [Atom,supp _ (lt_of_not_ge hs),highWindow,hs]

end FlipHarm.Conductor.ZeroSquare
end
