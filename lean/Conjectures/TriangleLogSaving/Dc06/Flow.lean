import Conjectures.TriangleLogSaving.Dc06.Sharp
import Conjectures.TriangleLogSaving.Dc06.Charges
import Conjectures.TriangleLogSaving.Dc06.Cost
import Conjectures.TriangleLogSaving.Dc06.Ports
import Conjectures.TriangleLogSaving.Da09.Flow

-- Adapted from our earlier DB12 argument.
-- Uses our verified DA09 layered flow theorem.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill
open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}
variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}


private theorem telescope {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℕ) (f : ℕ → ℝ)
    (q r u e : ℝ) (hq : 0 ≤ q) (he : 0 ≤ e) (hu : 0 ≤ u) (hs : u ≤ 1/1000)
    (hr : 0 < r) (herr : n*e ≤ u)
    (left : q*(1-f 1-10*u) ≤ c 0*((1+u)*r))
    (right : q*(f n-10*u) ≤ c n*((1+u)*r))
    (mid : ∀ i, 1 ≤ i → i < n → q*(f i-f (i+1)-e) ≤ c i*((1+u)*r)) :
    ⌊(1-40*u)*q/r⌋₊ ≤ ∑ i ∈ range (n+1), c i := by
  have pref (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) :
      q*(1-f i-10*u-i*e) ≤ (↑(∑ j ∈ range i, c j) : ℝ)*((1+u)*r) := by
    induction i, hi using Nat.le_induction with
    | base =>
      simp only [sum_range_one,Nat.cast_one]
      linarith only [left,mul_nonneg hq he]
    | succ i hi ih =>
      rw [sum_range_succ,Nat.cast_add _ (c i),Nat.cast_add i 1,Nat.cast_one]
      linarith only [ih (by omega),mid i hi (by omega)]
  have hn' : 0 ≤ 1-40*u := by linarith
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (Nat.floor_le (div_nonneg (mul_nonneg hn' hq) hr.le)).trans ?_
  rw [div_le_iff₀ hr, sum_range_succ,Nat.cast_add]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+u)
  linarith only [pref n hn le_rfl,right,mul_le_mul_of_nonneg_left herr hq,
    mul_nonneg hq hu,mul_nonneg hq (sq_nonneg u)]

private theorem smallErr (g : Env m K Z N D X V d δ u) :
    ((2*K : ℕ):ℝ)*(1/log Z^3) ≤ u := by
  have hl := g.large
  have hk : (10:ℝ)^6*m ≤ K := by
    have h : 10^6*m ≤ K := by nlinarith [g.scale,g.mp]
    exact_mod_cast h
  have hu : 2 ≤ u*log Z := by
    linarith only [mul_le_mul_of_nonneg_left (hk.trans g.l) g.eps.le,g.inv]
  have hL : 0 < log Z := by linarith
  push_cast
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (log Z)),g.l,
    (show log Z ≤ log Z^2 from le_self_pow₀ (by linarith) (by decide))]

theorem flow {s t : ℕ × ℕ} {i j : ℕ} (g : Route m K Z N D X V d δ u s t)
    (hs : valid b m i s) (ht : valid b m j t) (c : ℕ) (hc : c < m^2) :
    ∃ R : ℕ → Finset (ℕ × ℕ),
      (∀ i ≤ 2*K, R i ⊆ road m K Z N s t c i V d δ ∧ (R i).card = load m N X V d δ u) ∧
      ∀ i < 2*K, ∀ p : ℕ, ((R i).filter fun e => e.2 = p).card =
        ((R (i+1)).filter fun e => e.1 = p).card := by
  apply Lad.layers (2*K) (fun i => road m K Z N s t c i V d δ) (load m N X V d δ u)
  intro U h0 hlast
  apply combineCharges g.toEnv hc U
  intro a ha
  let l := lane m K c a
  have hlane := safeLane g.toEnv hc ha
  let r := fun i => width m K i δ
  let v := fun i => mark m K s t l i V d δ
  let Df := fun i => charge m K Z N s t l i V d δ U
  let f := fun i => freq Z (r i) (v i) (U i)
  have hk := g.k
  have hd : 1 < d := by linarith [g.gap,g.wide]
  have hv : 1 < V := by linarith [g.wide]
  have hx : 1 < X := by nlinarith [g.prod]
  have hrate : 0 < rate X V d := mul_pos (mul_pos (log_pos hv) (log_pos hd)) (log_pos hx)
  have hL : 0 < log Z := by linarith [g.large]
  have hq : 0 ≤ qty m N X δ := by
    have hs : 0 ≤ sg N := by linarith [g.one]
    have hp : 0 ≤ X := by linarith
    have hd' := g.pos
    have hδ : 0 ≤ 1-2*δ := by linarith [g.tiny]
    unfold qty Spill.B Spill.A w
    positivity
  refine telescope (n := 2*K) (by omega) Df f (qty m N X δ) (rate X V d) u
    (1/log Z^3) hq (by positivity) g.eps.le g.sm hrate (smallErr g.toEnv) ?_ ?_ ?_
  · obtain ⟨ha,hb,_,_,h1,_,h2,hl,hr⟩ := ports g.toEnv hs 0 (Or.inl rfl)
    have h := (sharp g.toEnv ha hb h1 h2 hl hr ∅ (U 1)).2
    simpa only [Df,charge,arch,fee,one_mul,f,r,v,qty,width,mark,h0,zero_add,show (1:ℕ) ≠ 2*K+1 by omega,
      show (1:ℕ) ≠ 0 by decide, ite_true,ite_false,true_or,false_or,or_true,Set.mem_univ,Set.notMem_empty,true_and,and_true] using! h
  · obtain ⟨ha,hb,_,_,h1,_,h2,hl,hr⟩ := ports g.toEnv ht (1/2) (Or.inr rfl)
    have h := (sharp g.toEnv ha hb h1 h2 hl hr (U (2*K)) ∅).1
    simpa only [Df,charge,arch,fee,one_mul,f,r,v,qty,width,mark,hlast,show 2*K ≠ 0 by omega,show 2*K ≠ 1 by omega,
      show 2*K ≠ 2*K+1 by omega,show 2*K+1 ≠ 0 by omega,
      ite_true,ite_false,true_or,false_or,or_true,Set.mem_univ,Set.notMem_empty,true_and,and_true] using! h
  · intro z hz hz'
    simpa only [Df,charge,arch,fee,ite_eq_right (show ¬(z=0 ∨ z=2*K) by omega),Nat.cast_mul]
      using cost g hlane hz hz' (U z) (U (z+1))

end Spill
