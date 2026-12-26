import Conjectures.ArxivProblems.HoweRigidTwo.Periods

/-!
An even moment with a power saving for the tail. The exceptional tuples
factor through a set with at most half as many points as their length.
-/
open Finset
open scoped BigOperators Classical
namespace RigidTwo.Periods

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- A tuple with no singleton fiber. -/
def Repeated (a : Fin (2*k) → ι) : Prop :=
  ¬ ∃ j, ∀ i, a i = a j → i = j

omit [Fintype ι] in
theorem few_values (a : Fin (2*k) → ι) (ha : Repeated a) :
    (univ.image a).card ≤ k := by
  have hf (x) (hx : x ∈ univ.image a) : 2 ≤ (univ.filter fun j => a j = x).card := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    by_contra! h
    have hh := card_le_one.mp (show (univ.filter fun i => a i = a j).card ≤ 1 from by omega)
    exact ha ⟨j, fun i hi => hh i (mem_filter.mpr ⟨mem_univ i,hi⟩) j
      (mem_filter.mpr ⟨mem_univ j,rfl⟩)⟩
  have hh := sum_le_sum hf
  rw [sum_const, smul_eq_mul, sum_card_fiberwise_eq_card_filter univ (univ.image a) a] at hh
  have eq : (univ.filter fun j => a j ∈ univ.image a) = univ :=
    filter_eq_self.mpr fun j h => mem_image_of_mem a h
  rw [eq, card_univ, Fintype.card_fin] at hh
  omega

theorem repeated_count (k : ℕ) (hk : 0 < k) :
    (univ.filter (Repeated (ι := ι) (k := k))).card ≤ Fintype.card ι ^ k * k^(2*k) := by
  let F : ((Fin k → ι) × (Fin (2*k) → Fin k)) → (Fin (2*k) → ι) :=
    fun b => b.1 ∘ b.2
  have hh : (univ.filter (Repeated (ι := ι) (k := k))) ⊆ univ.image F := by
    intro a ha
    have hr := (mem_filter.mp ha).2
    let S := univ.image a
    have hs : Fintype.card ↥S ≤ Fintype.card (Fin k) := by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact few_values a hr
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
    have hn : Nonempty ↥S := by
      let j : Fin (2*k) := ⟨0,by omega⟩
      exact ⟨a j,mem_image_of_mem a (mem_univ j)⟩
    let pick (j : Fin (2*k)) : ↥S := ⟨a j,mem_image_of_mem a (mem_univ j)⟩
    refine mem_image.mpr ⟨(fun x => (Function.invFun e x).val, fun j => e (pick j)),mem_univ _,?_⟩
    funext j
    exact congrArg Subtype.val (Function.leftInverse_invFun e.injective (pick j))
  have hu := (card_le_card hh).trans card_image_le
  simpa [card_univ, Fintype.card_fun] using hu

variable {X : ℕ} {p : ι → ℕ} {f : ι → ℕ → ℝ}

theorem moment (h : Law X p f) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ i ∈ range n, (∑ j, f j i)^(2*k) ≤
      ((Fintype.card ι : ℝ)^(2*k) * (X:ℝ)^(2*k) +
        (Fintype.card ι : ℝ)^k * (k:ℝ)^(2*k) * n) * (2:ℝ)^(2*k) := by
  let T := Fin (2*k) → ι
  let A : Finset T := univ.filter Repeated
  let b := (2:ℝ)^(2*k)
  let c := (X:ℝ)^(2*k) * b
  have hu (a : T) : ∑ i ∈ range n, ∏ j, f (a j) i ≤ c + if a ∈ A then n*b else 0 := by
    by_cases ha : a ∈ A
    · rw [ite_eq_left ha]
      refine le_trans (sum_le_sum fun i (_ : i ∈ range n) =>
        (le_abs_self _).trans (term h a i)) ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      exact le_add_of_nonneg_left (by unfold c b; positivity)
    · rw [ite_eq_right ha, add_zero]
      have hh : ¬ Repeated a := fun hh => ha (mem_filter.mpr ⟨mem_univ _,hh⟩)
      obtain ⟨j,hj⟩ := not_not.mp hh
      exact minor h a j hj n
  simp_rw [Fintype.sum_pow]
  rw [sum_comm]
  refine (sum_le_sum (fun a _ => hu a)).trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,nsmul_eq_mul]
  have hl : (A.card:ℝ) ≤ (Fintype.card ι : ℝ)^k * (k:ℝ)^(2*k) := by
    exact_mod_cast repeated_count (ι := ι) k hk
  push_cast
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hl
    (by unfold b; positivity))) ?_
  unfold c b
  exact le_of_eq (by ring)

/-- Conditions for the exceptional set to have density at most 2/P on
any interval of length at least y. -/
structure Window (X s P y : ℕ) : Prop where
  fits : ∃ k : ℕ, 0 < k ∧ (8*X)^(2*k)*P ≤ y ∧ (8*k)^(2*k)*P ≤ s^k

theorem Window.extend {s S P y z : ℕ} (hw : Window X s P y) (hs : s ≤ S) (hy : y ≤ z) :
    Window X S P z := by
  obtain ⟨k,hk,h1,h2⟩ := hw.fits
  exact ⟨k,hk,h1.trans hy,h2.trans (Nat.pow_le_pow_left hs _)⟩

set_option maxHeartbeats 600000 in
theorem tail (h : Law X p f) {P n : ℕ} (hw : Window X (Fintype.card ι) P n)
    (hs : 0 < Fintype.card ι) (S : Finset ℕ) (hS : S ⊆ range n)
    (hh : ∀ i ∈ S, (Fintype.card ι:ℝ) ≤ 4 * ∑ j, f j i) :
    S.card * P ≤ 2*n := by
  obtain ⟨k,hk,h1,h2⟩ := hw.fits
  let s : ℝ := Fintype.card ι
  have hs0 : 0 < s := by unfold s; exact_mod_cast hs
  have hlow : S.card * s^(2*k) ≤
      (4:ℝ)^(2*k) * (∑ i ∈ range n, (∑ j, f j i)^(2*k)) := by
    rw [mul_sum]
    refine le_trans (b := ∑ _ ∈ S, s^(2*k)) (by rw [sum_const,nsmul_eq_mul]) ?_
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => ?_))
    · rw [← mul_pow]
      exact pow_le_pow_left₀ hs0.le (hh i hi) _
    · rw [pow_mul, pow_mul]
      positivity
  have hx : (8*(X:ℝ))^(2*k)*P ≤ n := by exact_mod_cast h1
  have hd : (8*(k:ℝ))^(2*k)*P ≤ s^k := by unfold s; exact_mod_cast h2
  have goal : (S.card:ℝ) * P ≤ 2*n := by
    apply le_of_mul_le_mul_right _ (pow_pos hs0 (2*k))
    calc
      _ = S.card * s^(2*k) * P := by ring
      _ ≤ 4^(2*k) * ((s^(2*k) * X^(2*k) + s^k * k^(2*k) * n) * 2^(2*k)) * P :=
          mul_le_mul_of_nonneg_right
            (hlow.trans (mul_le_mul_of_nonneg_left (moment h hk n) (by positivity))) (by positivity)
      _ = ((8*(X:ℝ))^(2*k)*P)*s^(2*k) + ((8*(k:ℝ))^(2*k)*P)*(s^k*n) := by
          simp only [show (8:ℝ) = 4*2 by norm_num, mul_pow]
          ring
      _ ≤ n*s^(2*k) + s^k*(s^k*n) := add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
            (mul_le_mul_of_nonneg_right hd (by positivity))
      _ = _ := by ring
  exact_mod_cast goal

end RigidTwo.Periods
