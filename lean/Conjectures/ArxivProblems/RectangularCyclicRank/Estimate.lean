import Mathlib
import Conjectures.ArxivProblems.RectangularCyclicRank.Filtration

/-!
# A bound for the unseen dimension

Control earlier columns by how many relations they share with the last.
Allow rank at most the target to make the estimate stable under adding
relations.
-/

/-! Growth up to saturation and the resulting two-parameter bound. -/

noncomputable section
namespace RectangularRank

open Polynomial Finset Module

variable {K : Type*} [Field K]

variable {V : Type*} [AddCommGroup V] [Module K V] {f : ℕ → ℕ → V}
  {s t : V →ₗ[K] V} {a b i : ℕ}

/-- An ordinary nonzero column of relations grows at least once per shift. -/
theorem expand_once (ht : ∀ r j, t (f r j) = f r (j+1))
    (hp : 0 < finrank K (edge K f i b)) (r : ℕ) :
    finrank K (edge K f i b) + r ≤ finrank K (edge K f i (b+r)) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hg := grow_one edge_bound edge_bound edge_widen (edge_shift ht)
      (show 0 < finrank K (edge K f i (b+r)) by omega)
    exact le_trans (Nat.add_le_add_right ih 1) hg

theorem free_widen (ht : ∀ r j, t (f r j) = f r (j+1))
    (h : FreeAt (edge K f i b) b) (r : ℕ) :
    FreeAt (edge K f i (b+r)) (b+r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.raise edge_widen (edge_shift ht)

/-- The absence of a common factor doubles the growth until saturation. -/
theorem expand_twice (ht : ∀ r j, t (f r j) = f r (j+1))
    (h : FreeAt (edge K f i b) b) (r : ℕ)
    (hr : finrank K (edge K f i b) + r ≤ b+1) :
    finrank K (edge K f i b) + 2*r ≤ finrank K (edge K f i (b+r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h₀ := free_widen ht h r
    change _ ≤ finrank K (edge K f i (b+r+1))
    by_cases e : edge K f i (b+r) = forms K (b+r)
    · have e' : finrank K (edge K f i (b+r)) = b+r+1 := by rw [e, forms_rank]
      have hg := grow_one edge_bound edge_bound edge_widen (edge_shift ht)
        (show 0 < finrank K (edge K f i (b+r)) by omega)
      omega
    have hg := grow_two edge_bound edge_bound edge_widen (edge_shift ht) h₀ e
    have := ih (by omega)
    omega

/-- Once the last column is full, the enlarged rectangle contains every
column needed to generate the space. -/
theorem saturated (hs : ∀ r j, s (f r j) = f (r+1) j)
    (full : edge K f a b = forms K b) {b₀ : ℕ} (hb : b₀ ≤ b)
    (gen : Submodule.span K {v | ∃ r j, j ≤ b₀ ∧ f r j = v} = ⊤) :
    rect K f a b = ⊤ := by
  have last (j : ℕ) (hj : j ≤ b) : f a j ∈ rect K f a b := by
    have h : (X:K[X])^j ∈ edge K f a b := by
      rw [full,form_iff,natDegree_X_pow]
      exact hj
    simpa only [row_power hj] using (edge_iff.mp h).2
  have stable : rect K f a b ≤ (rect K f a b).comap s := by
    apply rect_le.mpr
    intro r j hr hj
    rw [Submodule.mem_comap, hs]
    rcases Nat.eq_or_lt_of_le (show r+1 ≤ a by omega) with h|h
    · rw [h]
      exact last j hj
    exact in_rect h hj
  apply top_unique
  rw [← gen, Submodule.span_le]
  rintro _ ⟨r, j, hj, rfl⟩
  have hj' := hj.trans hb
  induction r with
  | zero =>
    by_cases ha : a = 0
    · subst a
      exact last j hj'
    exact in_rect (Nat.pos_of_ne_zero ha) hj'
  | succ r ih =>
    rw [← hs]
    exact stable ih

/-- Count nonzero steps once, full steps twice. -/
theorem step_cost (hs : ∀ r j, s (f r j) = f (r+1) j)
    (ht : ∀ r j, t (f r j) = f r (j+1))
    (h : FreeAt (edge K f a b) b) {u r : ℕ} (hu : 0 < u)
    (he : finrank K (edge K f a b) = u+1) (hr : r+u = b) (hi : i ≤ a) :
    ∃ w : ℕ, finrank K (edge K f i b) ≤ u*w ∧
      finrank K (edge K f i b) + r*w ≤ finrank K (edge K f i (b+r)) := by
  have hle : edge K f i b ≤ edge K f a b := edge_mono hs hi
  let := bounded_finite (edge_bound (K := K) (f := f) (i := a) (b := b))
  have hdim := Submodule.finrank_mono hle
  by_cases e : finrank K (edge K f i b) = u+1
  · have same := Submodule.eq_of_le_of_finrank_eq hle (e.trans he.symm)
    have h' : FreeAt (edge K f i b) b := same.symm ▸ h
    have hg := expand_twice ht h' r (by omega)
    exact ⟨2, by omega, by omega⟩
  by_cases h₀ : finrank K (edge K f i b) = 0
  · exact ⟨0,by simp [h₀],by simp [h₀]⟩
  exact ⟨1,by omega,by simpa using expand_once ht (Nat.pos_of_ne_zero h₀) r⟩

theorem joint_cost [FiniteDimensional K V] (hs : ∀ r j, s (f r j) = f (r+1) j)
    (ht : ∀ r j, t (f r j) = f r (j+1))
    (h : FreeAt (edge K f a b) b) {u r : ℕ} (hu : 0 < u)
    (he : finrank K (edge K f a b) = u+1) (hr : r+u = b) (hi : i ≤ a) :
    ∃ w : ℕ, i*(b+1) ≤ finrank K (rect K f i b) + u*w ∧
      finrank K (rect K f i (b+r)) + r*w ≤ finrank K (rect K f i b) + r*i := by
  induction i with
  | zero =>
    have e (c : ℕ) : rect K f 0 c = ⊥ := bot_unique (rect_le.mpr fun _ _ hf => (by omega))
    exact ⟨0,by simp,by rw [e (b+r), e b]⟩
  | succ i ih =>
    obtain ⟨w,hw,hw'⟩ := ih (by omega)
    obtain ⟨v,hv,hv'⟩ := step_cost hs ht h hu he hr (show i ≤ a by omega)
    have e (c : ℕ) := rect_rank (K := K) (f := f) (i := i) (b := c)
    have esp := e b
    have ewide := e (b+r)
    refine ⟨w+v,?_,?_⟩
    · rw [Nat.succ_mul, Nat.mul_add u]
      omega
    · rw [Nat.mul_succ, Nat.mul_add r]
      omega

/-- A certificate for the dimension loss, in terms of the two rectangle sizes. -/
theorem bonus_witness [FiniteDimensional K V] (hs : ∀ r j, s (f r j) = f (r+1) j)
    (ht : ∀ r j, t (f r j) = f r (j+1))
    (hgen : Submodule.span K {v | ∃ r j, j ≤ b ∧ f r j = v} = ⊤)
    (hb : 0 < b) (h : FreeAt (edge K f a b) b) :
    ∃ u v : ℕ, u ≤ b ∧ (a+1)*(b+1) ≤ finrank K (rect K f (a+1) b) + u*v + 1 ∧
      finrank K V ≤ finrank K (rect K f (a+1) b) + (b-u)*(a-v) := by
  have hu₀ := h.two edge_bound hb
  have hi := bounded_rank (edge_bound (K := K) (f := f) (i := a) (b := b))
  let u := finrank K (edge K f a b) - 1
  let r := b-u
  have he : finrank K (edge K f a b) = u+1 := by unfold u; omega
  have hr : r+u = b := by unfold r u; omega
  have hwide := expand_twice ht h r (by omega)
  have hall := full_of_rank (edge_bound (K := K) (f := f) (i := a) (b := b+r)) (by omega)
  have etop := saturated hs hall (Nat.le_add_right _ _) hgen
  obtain ⟨w, hw, cost⟩ := joint_cost hs ht h (show 0 < u by omega) he hr (le_refl a)
  rw [etop,finrank_top] at cost
  have final := rect_rank (K := K) (f := f) (i := a) (b := b)
  refine ⟨u,w+1,by omega,?_,?_⟩
  · rw [Nat.succ_mul a, Nat.mul_succ u]
    omega
  · have keep : r*a ≤ r*(a-(w+1)) + (r*w+r) := by
      rw [← Nat.mul_succ, ← Nat.mul_add]
      exact Nat.mul_le_mul_left r (by omega)
    change _ ≤ _ + r*_
    omega

end RectangularRank

end
