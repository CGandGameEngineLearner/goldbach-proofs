import Mathlib
import Conjectures.Collatz.GapRelative

open Finset Filter Topology

private lemma relative_point {n d k q f c : ℕ} (hn : 0 < n) (hq : 0 < q) (hk : k ≤ d)
    (h : n * (q*f) ≤ (n + 3*k^2)*c ∧ n*c ≤ n*(q*f) + 3*k^2*c) :
    |(f : ℝ) - c/(q:ℝ)| ≤ 3 * ((d:ℝ)^2 / n) * ((c:ℝ)/q) := by
  have h1 : (n:ℝ) * (q*(f:ℝ)) ≤ (n + 3*(k:ℝ)^2)*c := by exact_mod_cast h.1
  have h2 : (n:ℝ)*c ≤ n*(q*(f:ℝ)) + 3*(k:ℝ)^2*c := by exact_mod_cast h.2
  have z : (k:ℝ)^2*c ≤ (d:ℝ)^2*c := by gcongr
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private lemma relative_pool {ι : Type} (s : Finset ι) (x b : ι → ℝ) (δ : ℝ)
    (h : ∀ i ∈ s, |x i - b i| ≤ δ * b i) :
    |(∑ i ∈ s, x i) - ∑ i ∈ s, b i| ≤ δ * ∑ i ∈ s, b i := by
  rw [← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

theorem Conjectures.Collatz.GapSelection : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ d : ℕ → ℕ, ∀ E : ℕ → ℕ → Finset ℕ, (∀ n k : ℕ, 1 ≤ k → k ≤ d n → ∀ y ∈ E n k, 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0) → (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ d n ∧ (E n k).Nonempty) → Filter.Tendsto (fun n : ℕ => (d n : ℝ) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) → Filter.Tendsto (fun n : ℕ => ((Finset.Icc 1 (d n)).sum (fun k => (E n k).sum (fun y => (N n y : ℝ)))) / ((Finset.Icc 1 (d n)).sum (fun k => ((E n k).card : ℝ) * (Nat.choose n k : ℝ) / (q k : ℝ)))) Filter.atTop (nhds 1))) := by
  intro t r i f q d E hB hE h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have e := h.eventually_lt_const (show (0:ℝ) < min (1/6) (ε/3) by positivity)
  filter_upwards [eventually_gt_atTop 0,e] with n hn small
  change (d n:ℝ)^2 / n < min (1/6) (ε/3) at small
  obtain ⟨hn',hε'⟩ := lt_min_iff.mp small
  have hN : 6*(d n)^2 ≤ n := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < n)] at hn'
    exact_mod_cast (show 6*(d n:ℝ)^2 ≤ n by linarith)
  let b (k : ℕ) := (n.choose k : ℝ)/q k
  let x (k : ℕ) := ∑ y ∈ E n k, (f n y : ℝ)
  let w (k : ℕ) := ((E n k).card:ℝ)*(n.choose k:ℝ)/q k
  let δ := 3*((d n:ℝ)^2/n)
  have hq (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  have pos : 0 < ∑ k ∈ Icc 1 (d n), w k := by
    refine sum_pos' (fun k _ => by unfold w; positivity) ?_
    obtain ⟨k,u,v,a⟩ := hE n
    have hw := card_pos.mpr a
    have hc := Nat.choose_pos (show k ≤ n by nlinarith)
    refine ⟨k,mem_Icc.mpr ⟨u,v⟩,?_⟩
    have := hq k
    unfold w
    positivity
  have bound (k : ℕ) (hk : k ∈ Icc 1 (d n)) : |x k - w k| ≤ δ * w k := by
    obtain ⟨u,v⟩ := mem_Icc.mp hk
    have d' : 6*k^2 ≤ n := le_trans (by gcongr) hN
    rw [show w k = ∑ _ ∈ E n k, b k by simp [w,b,mul_div_assoc]]
    apply relative_pool (E n k) (fun y => (f n y:ℝ)) (fun _ => b k)
    intro y hy
    obtain ⟨a,c,g⟩ := hB n k u v y hy
    exact relative_point hn (hq k) v (Conjectures.Collatz.GapRelative n k y u a c g d')
  have tot := relative_pool _ _ _ _ bound
  change dist ((∑ k ∈ Icc 1 (d n), x k) / ∑ k ∈ Icc 1 (d n), w k) 1 < ε
  rw [Real.dist_eq,div_sub_one pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  exact tot.trans_lt (mul_lt_mul_of_pos_right (show δ < ε by unfold δ; linarith) pos)
