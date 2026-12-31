import Conjectures.TriangleLogSaving.Gq10.BCut

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Compare with its original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace EngineD

open scoped Topology

open Crown
def PlaneBound (N : ℕ) : Prop :=
    ∀ (T : ℕ) (a b c : ℤ), T ≤ N → a ≠ 0 → b ≠ 0 → |a| ≤ 20 → |b| ≤ 20 →
    (∀ i ∈ range T, ∀ j ∈ range T, c + a*i+b*j ∈ Set.Icc (8*(N:ℤ)) (15*N)) →
    ∀ (f g : ℕ → ℝ), (∀ i ∈ range T, |f i| ≤ 1) → (∀ j ∈ range T, |g j| ≤ 1) →
    ∀ (R : Finset (ℤ × ℤ × ℤ)), R.card ≤ 130 →
    let I := (range T ×ˢ range T).filter fun z =>
      ∀ r ∈ R, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ r.1 + r.2.1*z.1 + r.2.2*z.2
    |∑ z ∈ I, delta N (c+a*z.1+b*z.2).toNat * f z.1 * g z.2| ≤ (N:ℝ)^2 / (level N)^500
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  {N T M : ℕ} {P R : Finset J} {f : J → (I → ℕ) → ℤ} {s : J → I → ℤ}

theorem comparison (hn : 15 ≤ N) (hl : 1 ≤ level N) (ht : T ≤ N) (hp : PlaneBound N)
    (hf : frame N T R f) (hs : Aff f s) (hr : R.card ≤ 130) (hP : P ⊆ R)
    {k : J} (hk : k ∈ R) (hk' : k ∉ P)
    {a b : I} (hab : a ≠ b) (ha : s k a ≠ 0) (hb : s k b ≠ 0)
    (ha' : |s k a| ≤ 20) (hb' : |s k b| ≤ 20)
    (hd : ∀ j ∈ P, s j a = 0 ∨ s j b = 0)
    {gate : (I → ℕ) → Prop} (hg : Stable gate b) (z : I → ℕ) (hz : z ∈ grid I T M) :
    |∑ i ∈ cells T M, ∑ j ∈ cells T M,
      (rate N * value gate N R P f (repl b (repl a z i) j) -
        value gate N R (insert k P) f (repl b (repl a z i) j))| ≤
        (N:ℝ)^2 / (level N)^500 := by
  let c := fun l => f l z - s l a * z a - s l b * z b
  let h := fun l (i j : ℕ) => c l + s l a * i + s l b * j
  let u := fun i j => repl b (repl a z i) j
  have es (l i j) : f l (u i j) = h l i j := stab hs l a b hab z i j
  have hz1 : z ∈ grid I T 1 := inGrid.mpr fun j => ⟨(inGrid.mp hz j).1,one_dvd _⟩
  have good (i) (hi : i ∈ range T) (j) (hj : j ∈ range T) (l) (hl : l ∈ R) :
      h l i j ∈ Set.Icc (8*(N:ℤ)) (15*N) := by
    rw [← es]
    exact hf _ (repl_grid (repl_grid hz1 a (mem_filter.mpr ⟨hi,one_dvd _⟩)) b
      (mem_filter.mpr ⟨hj,one_dvd _⟩)) l hl
  let A := P.filter fun l => s l b = 0
  let B := P.filter fun l => s l b ≠ 0
  let F := fun i => if M ∣ i then if gate (repl a z i) then ∏ l ∈ A, point N (h l i 0) else 0 else 0
  let G := fun j => if M ∣ j then ∏ l ∈ B, point N (h l 0 j) else 0
  have hzero : 0 ∈ range T := mem_range.mpr ((Nat.zero_le _).trans_lt (inGrid.mp hz a).1)
  have fn (i) (hi : i ∈ range T) : |F i| ≤ 1 := by
    dsimp [F]
    split
    swap
    · norm_num
    split
    · rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun l hl =>
        pt_le hn (good i hi 0 hzero l (hP (mem_filter.mp hl).1))
    norm_num
  have gn (j) (hj : j ∈ range T) : |G j| ≤ 1 := by
    dsimp [G]
    split
    · rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun l hl =>
        pt_le hn (good 0 hzero j hj l (hP (mem_filter.mp hl).1))
    norm_num
  let tags := R.image fun l => (c l,s l a,s l b)
  have hq := hp T (s k a) (s k b) (c k) ht ha hb ha' hb' (fun i hi j hj => good i hi j hj k hk)
    F G fn gn tags (card_image_le.trans hr)
  let q := fun i j => (if dry N R f (u i j) then delta N (h k i j).toNat * F i * G j else 0)
  have hq' : |∑ i ∈ range T, ∑ j ∈ range T, q i j| ≤ (N:ℝ)^2 / (level N)^500 := by
    refine (le_of_eq ?_).trans hq
    rw [sum_filter,sum_product]
    simp only [q,dry,es,tags,forall_mem_image,h]
  have splitProd (i j) :
      (∏ l ∈ P, point N (f l (u i j))) =
      (∏ l ∈ A, point N (h l i 0)) * ∏ l ∈ B, point N (h l 0 j) := by
    rw [← prod_filter_mul_prod_filter_not P (fun l => s l b = 0)]
    congr 1
    · refine prod_congr rfl fun l hl => ?_
      simp [es,h,(mem_filter.mp hl).2]
    · refine prod_congr rfl fun l hl => ?_
      simp [es,h,(hd _ (mem_filter.mp hl).1).resolve_right (mem_filter.mp hl).2]
  have eq :
      (∑ i ∈ cells T M, ∑ j ∈ cells T M,
      (rate N * value gate N R P f (u i j) - value gate N R (insert k P) f (u i j))) =
      (∑ i ∈ range T, ∑ j ∈ range T, q i j) / (2*level N) := by
    rw [cells,sum_filter,sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_filter,sum_div,ite_sum_zero]
    refine sum_congr rfl fun j hj => ?_
    unfold q F G
    by_cases mi : M ∣ i
    · rw [ite_eq_left mi,ite_eq_left mi]
      by_cases mj : M ∣ j
      · rw [ite_eq_left mj,ite_eq_left mj,subtract hk hk' _ (by
          rw [es];exact le_trans (by positivity) (good i hi j hj _ hk).1),splitProd,es]
        have e : gate (u i j) ↔ gate (repl a z i) := hg _ _
        by_cases g : gate (repl a z i)
        · simp only [e,g,true_and,ite_true]
          split <;> ring
        simp [e,g]
      simp [mj]
    simp [mi]
  change |∑ i ∈ cells T M, ∑ j ∈ cells T M,
      (rate N * value gate N R P f (u i j) - value gate N R (insert k P) f (u i j))| ≤ _
  rw [eq, abs_div, abs_of_nonneg (by linarith : 0 ≤ 2*level N)]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans hq'

end EngineD
