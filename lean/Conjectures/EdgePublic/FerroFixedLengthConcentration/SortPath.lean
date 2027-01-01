import Conjectures.EdgePublic.FerroFixedLengthConcentration.SortHamming

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {l D : ℕ}

lemma ker_read_exists {s : ℝ} {w : W l} (hw : 0 < ker l s w) :
    ∃ n, ∃ a : Fin n → E l, readWord a = w := by
  by_contra! h
  let F := fun v : W l => if v = w then (1:ℝ) else 0
  have he := ker_series F s
  have hu : ∀ (n : ℕ) (a : Fin n → E l), F (readWord a) = 0 :=
    fun n a => ite_eq_right (h n a)
  simp only [hu,sum_const_zero,mul_zero,tsum_zero] at he
  simp [F] at he
  exact hw.ne' he

lemma read_fix {n : ℕ} (a : Fin n → E l) (x : X l)
    (ha : ∀ e ∈ (readWord a).2, ¬ endsAt e x) : (readWord a).1 x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨i,b⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n+1) => E l)).surjective a
    rw [read_snoc] at ha ⊢
    simp only [combine,tick,zeroW,one_mul,Perm.mul_apply,mem_union,mem_insert,notMem_empty,
      or_false] at ha ⊢
    have hi := not_or.mp (ha i (Or.inl rfl))
    rw [ih b (fun e he => ha e (Or.inr he))]
    exact swap_apply_of_ne_of_ne hi.1 hi.2

theorem ker_stationary {s : ℝ} {w : W l} (hw : 0 < ker l s w) (x : X l)
    (ha : ∀ e ∈ w.2, ¬ endsAt e x) : w.1 x = x := by
  obtain ⟨n,a,rfl⟩ := ker_read_exists hw
  exact read_fix a x ha

def terminals (S : Finset (E l)) : Finset (X l) := S.image Prod.fst ∪ S.image tip

lemma terminals_card (S : Finset (E l)) : (terminals S).card ≤ 2 * S.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma in_terminals {S : Finset (E l)} {e : E l} {x : X l}
    (he : e ∈ S) (hx : endsAt e x) : x ∈ terminals S := by
  rcases hx with rfl|rfl
  · exact mem_union_left _ (mem_image_of_mem Prod.fst he)
  · exact mem_union_right _ (mem_image_of_mem tip he)

lemma hd_round {s : ℝ} {w : W l} (hw : 0 < ker l s w) :
    hdPerm w.1 (roundPerm w.2) ≤ 2*∑ e, bad e w := by
  let S := univ.filter (fun e => e ∈ w.2 ∧
    ¬ (alone w.2 e ∧ w.1 e.1 = tip e ∧ w.1 (tip e) = e.1))
  have hs : (∑ e, bad e w) = (S.card : ℝ) := by
    simp only [bad,sum_boole,S]
  rw [hs]
  refine (hd_bound (terminals S) ?_).trans (by exact_mod_cast terminals_card S)
  intro x hx
  by_cases h : ∃ e ∈ w.2, endsAt e x
  · obtain ⟨e,he,hx'⟩ := h
    have hn : e ∉ S := fun h => hx (in_terminals h hx')
    have hh : alone w.2 e ∧ w.1 e.1 = tip e ∧ w.1 (tip e) = e.1 := by
      by_contra hh
      exact hn (mem_filter.mpr ⟨mem_univ _,he,hh⟩)
    rw [round_eq (show picks w.2 e x from ⟨he,hh.1,hx'⟩)]
    change w.1 x = swap e.1 (tip e) x
    rcases hx' with rfl|rfl
    · rw [swap_apply_left,hh.2.1]
    · rw [swap_apply_right,hh.2.2]
  push Not at h
  rw [ker_stationary hw x h,round_fix]
  rintro ⟨e,he⟩
  exact h e he.1 he.2.2

theorem score_bad (k : ℕ) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (p : FixedClock.Path l D)
    {s : ℝ} (hp : ∀ i, 0 < ker l s (p i)) :
    |score k a (net p) - score k a (sorted (mask p))| ≤
      2*(k:ℝ)*∑ z : Slot l D, bad z.2 (p z.1) := by
  rw [Fintype.sum_prod_type]
  apply (score_hd k a ha _ _).trans
  rw [two_mul,add_mul,← mul_add,← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sorted,net,Finset.mul_sum]
  refine (hd_joined _ _).trans (sum_le_sum fun i _ => ?_)
  rw [layer_mask]
  exact hd_round (hp i)

theorem score_insert (k : ℕ) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (p : FixedClock.Path l D)
    (i : T D) (A B : Perm (X l)) (S R : Finset (E l)) (e : E l) :
    |score k a (net (Function.update p i (A * tau l e * B,S))) -
      score k a (net (Function.update p i (A*B,R)))| ≤ 2*(k:ℝ) := by
  obtain ⟨u,v,h⟩ := FixedClock.net_split p i
  rw [h,h,mul_comm (2:ℝ)]
  apply (score_hd _ _ ha _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change hdPerm (u * (A * tau l e * B) * v) (u * (A*B) * v) ≤ 2
  rw [show u * (A * tau l e * B) * v = u*A * tau l e * (B*v) by group,
    show u * (A*B) * v = (u*A)*(B*v) by group]
  exact hd_swap _ _ _ _

end FTOD.FLC
