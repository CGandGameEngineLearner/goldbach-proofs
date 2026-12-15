import Conjectures.Goldbach.PoleLong.RadialEndpoint

/-! At a point maximising |g| the outer interpolation nodes can be shared
by all nearby points. A single sample per outer scale suffices. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial Partial
open scoped Classical

variable {v : ℕ → ℝ} {z : ℝ} {S F : Finset ℕ} {a : ℕ}

/-- This inequality does not need separated radii. -/
theorem inner_estimate (hi : Set.InjOn v (insert a S : Finset ℕ))
    (ha : a ∉ S) (g : ℝ[X]) (hg : g.natDegree ≤ S.card)
    (hm : ∀ i ∈ S, |eval (v i) g| ≤ |eval z g|)
    (ht : (∑ i ∈ S, |weight v z (insert a S) i|) ≤ 1/2) :
    |eval z g| ≤ 3*|eval (v a) g| := by
  let T := insert a S
  let w := weight v z T
  have hsum : ∑ i ∈ T, w i = 1 := by
    unfold w weight
    rw [← eval_finsetSum,Lagrange.sum_basis hi (insert_nonempty a S),eval_one]
  have hdeg : g.natDegree < T.card := by rw [card_insert_of_notMem ha]; omega
  have he : eval z g = ∑ i ∈ T, eval (v i) g * w i := by
    have hd : g.degree < ↑T.card := degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
    have h := congrArg (eval z) (Lagrange.eq_interpolate hi hd)
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,w,weight,T] using h
  change ∑ i ∈ S, |w i| ≤ 1/2 at ht
  rw [sum_insert ha] at he hsum
  have hw : |w a| ≤ 3/2 := by
    have hv := abs_le.mp ((abs_sum_le_sum_abs w S).trans ht)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht' : |∑ i ∈ S, eval (v i) g * w i| ≤ |eval z g| * (1/2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hm i hi) (abs_nonneg _)
  have hb := (congrArg abs he).le.trans (abs_add_le _ _)
  rw [abs_mul] at hb
  linarith [mul_le_mul_of_nonneg_left hw (abs_nonneg (eval (v a) g))]

def inner (v : ℕ → ℝ) (z : ℝ) (F S : Finset ℕ) :=
  F.filter fun a => ∀ i ∈ S, 7*radius v z a < radius v z i

theorem inner_large (hs : S ⊆ F) (hr : separated v z S)
    (g : ℝ[X]) (hg : g.natDegree ≤ S.card)
    (hm : ∀ i ∈ F, |eval (v i) g| ≤ |eval z g|) :
    inner v z F S ⊆ large v z g F := by
  intro a ha
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  have hne (i : ℕ) (hi : i ∈ S) : v a ≠ v i := by
    intro he
    have h := hd i hi
    unfold radius at h
    rw [he] at h
    linarith [abs_nonneg (v i-z)]
  have hna : a ∉ S := fun h => hne a h rfl
  have ht := tail_bound (v:=v) (z:=z) hna (t:=6)
    (fun i hi => by linarith [hd i hi])
  have hinj : Set.InjOn v (insert a S : Finset ℕ) := by
    intro i hi j hj hij
    rcases mem_insert.mp hi with hi|hi' <;> rcases mem_insert.mp hj with hj|hj'
    · exact hi.trans hj.symm
    · exact False.elim (hne j hj' (hi ▸ hij))
    · exact False.elim (hne i hi' (hj ▸ hij.symm))
    · exact hr.inj hi' hj' hij
  exact mem_filter.mpr ⟨ha,inner_estimate hinj hna g hg (fun i hi => hm i (hs hi))
    (by linarith [norm_bound hr])⟩

def supported (n : ℕ) (F : Finset ℕ) (q : ℕ) : Prop :=
  ∃ S ⊆ F, deg n ≤ S.card ∧ separated value (value q) S ∧
    9*cap n ≤ (inner value (value q) F S).card

theorem lonely_max {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) (hd : ¬canDrop n p) :
    ∃ q ∈ fibre n p, ¬ supported n (fibre n p) q := by
  obtain ⟨g,hg,i,hi,h⟩ := peak hn hp hd
  let F := fibre n p
  obtain ⟨q,hq,hm⟩ := F.exists_max_image (fun j => |eval (value j) g|) ⟨i,hi⟩
  have hu : (∑ j ∈ F, (eval (value j) g)^2) < (cap n:ℝ) * (eval (value q) g)^2 := by
    apply h.trans_le
    rw [← sq_abs (eval (value q) g),sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hm p (mem_fibre hp)) (Nat.cast_nonneg _))
      (hm i hi) (abs_nonneg _) (by positivity)
  refine ⟨q,hq,?_⟩
  rintro ⟨S,hs,hc,hr,hl⟩
  have hcard := hl.trans (card_le_card (inner_large hs hr g (hg.trans hc) hm))
  have ht : (9*(cap n:ℝ)) * (eval (value q) g)^2 ≤ 9 * ∑ j ∈ F, (eval (value j) g)^2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
      (9:ℝ)*cap n ≤ (large value (value q) g F).card) (sq_nonneg _)).trans (large_energy _ _ _ _)
  linarith

def ready (n : ℕ) (F : Finset ℕ) : Prop := ∀ q ∈ F, supported n F q

theorem goal_of_neighbours {n : ℕ} (hn : 93 ≤ n)
    (h : ∀ p ∈ central n, n-p ∈ central n →
      ready n (fibre n p) ∨ ready n (fibre n (n-p))) : GoalAt n := by
  by_contra hf
  obtain ⟨p,hp,ht,h₁,h₂⟩ := failure_heavy_pair hn hf
  rcases h p hp ht with h|h
  · obtain ⟨q,hq,hq'⟩ := lonely_max hn hp h₁
    exact hq' (h q hq)
  · obtain ⟨q,hq,hq'⟩ := lonely_max hn ht h₂
    exact hq' (h q hq)

end HeckeShadow.Radial
