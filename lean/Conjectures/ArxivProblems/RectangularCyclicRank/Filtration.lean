import Mathlib

/-!
# Rectangular filtrations

Polynomial growth with a full-degree element and no fixed divisor.
The two linear shifts give compatible spaces of leading relations.
-/

/-! Growth of spaces of binary forms over an arbitrary field. -/

noncomputable section
namespace RectangularRank

open Polynomial Finset Module

variable {K : Type*} [Field K]

/-- Binary forms in the second coordinate, in the affine chart. -/
abbrev forms (F : Type*) [Field F] (d : ℕ) : Submodule F F[X] :=
  degreeLE F (d : WithBot ℕ)

variable {U W : Submodule K K[X]} {b : ℕ}

theorem form_iff {p : K[X]} : p ∈ forms K b ↔ p.natDegree ≤ b :=
  mem_degreeLE.trans natDegree_le_iff_degree_le.symm

theorem forms_finite (F : Type*) [Field F] (n : ℕ) : FiniteDimensional F (forms F n) := by
  unfold forms
  rw [← degreeLT_succ_eq_degreeLE]
  exact (degreeLTEquiv F _).symm.finiteDimensional

theorem forms_rank (F : Type*) [Field F] (n : ℕ) : finrank F (forms F n) = n+1 := by
  unfold forms
  rw [← degreeLT_succ_eq_degreeLE, (degreeLTEquiv F _).finrank_eq]
  simp

theorem bounded_finite (h : U ≤ forms K b) : FiniteDimensional K U := by
  let := forms_finite K b
  exact Submodule.finiteDimensional_of_le h

theorem bounded_rank (h : U ≤ forms K b) : finrank K U ≤ b+1 := by
  let := forms_finite K b
  exact (Submodule.finrank_mono h).trans_eq (forms_rank K b)

theorem full_of_rank (h : U ≤ forms K b) (e : b+1 ≤ finrank K U) :
    U = forms K b := by
  let := forms_finite K b
  exact Submodule.eq_of_le_of_finrank_eq h ((bounded_rank h).antisymm e |>.trans
    (forms_rank K b).symm)

/-- There is no common projective zero, including the direction at infinity. -/
def FreeAt (U : Submodule K K[X]) (b : ℕ) : Prop :=
  (∃ p ∈ U, p ≠ 0 ∧ p.natDegree = b) ∧ (∀ g : K[X], (∀ p ∈ U, g ∣ p) → IsUnit g)

theorem FreeAt.raise (h : FreeAt U b) (hle : U ≤ W) (hx : ∀ p ∈ U, X*p ∈ W) :
    FreeAt W (b+1) := by
  obtain ⟨⟨p,hp,hne,hdeg⟩,hdiv⟩ := h
  exact ⟨⟨X*p, hx p hp, mul_ne_zero X_ne_zero hne, by rw [natDegree_X_mul hne, hdeg]⟩,
    fun g hg => hdiv g fun q hq => hg q (hle hq)⟩

theorem shift_pow (hx : ∀ p ∈ U, p.natDegree < b → X*p ∈ U) {p : K[X]} (hp : p ∈ U)
    (hn : p ≠ 0) (j : ℕ) (hj : p.natDegree+j ≤ b) : X^j * p ∈ U := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    apply hx _ (ih (by omega))
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow]
    omega

theorem shift_mul (hx : ∀ p ∈ U, p.natDegree < b → X*p ∈ U) {p : K[X]} (hp : p ∈ U)
    (hn : p ≠ 0) (q : K[X]) (hq : (p*q).natDegree ≤ b) : p*q ∈ U := by
  by_cases h : q = 0
  · simp [h]
  rw [natDegree_mul hn h] at hq
  rw [mul_comm, ← sum_monomial_eq q, Polynomial.sum, Finset.sum_mul]
  apply U.sum_mem
  intro j hj
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, C_mul']
  exact U.smul_mem _ (shift_pow hx hp hn _ (le_trans
    (Nat.add_le_add_left (le_natDegree_of_ne_zero (mem_support_iff.mp hj)) _) hq))

/-- In one variable a proper primitive space cannot be closed under all
shifts which stay in its degree box. -/
theorem full_of_closed (hu : U ≤ forms K b) (h : FreeAt U b)
    (hx : ∀ p ∈ U, p.natDegree < b → X*p ∈ U) : U = forms K b := by
  classical
  obtain ⟨p,hp,hn,hb⟩ := h.1
  have ex : ∃ m : ℕ, ∃ g ∈ U, g ≠ 0 ∧ g.natDegree = m := ⟨_,p,hp,hn,hb⟩
  obtain ⟨g,hg,hgn,he⟩ := Nat.find_spec ex
  have hunit : IsUnit g := by
    by_cases e : g.natDegree = 0
    · exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hgn, e, Nat.cast_zero])
    refine h.2 g fun f hf => ?_
    have hrem := natDegree_mod_lt f e
    have hmul : (g*(f/g)).natDegree ≤ b := by
      have : g*(f/g) = f - f % g := by rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
      rw [this]
      exact (natDegree_sub_le _ _).trans (max_le (form_iff.mp (hu hf))
        (hrem.le.trans (form_iff.mp (hu hg))))
    have hmod : f % g ∈ U := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact U.sub_mem hf (shift_mul hx hg hgn _ hmul)
    have hz : f % g = 0 := by
      by_contra hne
      exact (Nat.find_min ex (show (f % g).natDegree < Nat.find ex by omega))
        ⟨_, hmod, hne, rfl⟩
    exact ⟨f/g, sub_eq_zero.mp (by rw [← EuclideanDomain.mod_eq_sub_mul_div, hz])⟩
  apply le_antisymm hu
  intro f hf
  obtain ⟨q,rfl⟩ := (hunit.dvd : g ∣ f)
  exact shift_mul hx hg hgn q (form_iff.mp hf)

theorem grow_one (hu : U ≤ forms K b) (hw : W ≤ forms K (b+1))
    (hle : U ≤ W) (hx : ∀ p ∈ U, X*p ∈ W) (hne : 0 < finrank K U) :
    finrank K U + 1 ≤ finrank K W := by
  let := bounded_finite hw
  let := bounded_finite hu
  let : Nontrivial U := finrank_pos_iff.mp hne
  obtain ⟨⟨p,hp⟩,hn⟩ := exists_ne (0 : U)
  have hp0 : p ≠ 0 := fun h => hn (Subtype.ext h)
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne hle fun he => ?_
  rw [← he] at hx
  have allpow (j : ℕ) : X^j * p ∈ U := by
    induction j with
    | zero => simpa
    | succ j ih => rw [pow_succ', mul_assoc]; exact hx _ ih
  have hd := form_iff.mp (hu (allpow (b+1)))
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hp0, natDegree_X_pow] at hd
  omega

theorem grow_two (hu : U ≤ forms K b) (hw : W ≤ forms K (b+1))
    (hle : U ≤ W) (hx : ∀ p ∈ U, X*p ∈ W) (h : FreeAt U b)
    (hne : U ≠ forms K b) : finrank K U + 2 ≤ finrank K W := by
  let := bounded_finite hw
  have h₁ : U < W ⊓ forms K b := by
    refine lt_of_le_of_ne (le_inf hle hu) fun he => hne (full_of_closed hu h ?_)
    intro p hp hd
    rw [he]
    refine ⟨hx p hp, form_iff.mpr ?_⟩
    by_cases h0 : p = 0
    · simp [h0]
    rw [natDegree_X_mul h0]
    exact hd
  have h₂ : W ⊓ forms K b < W := by
    obtain ⟨p,hp,hn,hb⟩ := h.1
    refine lt_of_le_of_ne inf_le_left fun he => ?_
    have hh := hx p hp
    rw [← he] at hh
    have hd := form_iff.mp hh.2
    rw [natDegree_X_mul hn, hb] at hd
    omega
  exact Nat.succ_le_of_lt (lt_of_le_of_lt
    (Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt h₁))
    (Submodule.finrank_lt_finrank_of_lt h₂))

theorem FreeAt.two (h : FreeAt U b) (hu : U ≤ forms K b) (hb : 0 < b) :
    2 ≤ finrank K U := by
  let := bounded_finite hu
  obtain ⟨p,hp,hn,hd⟩ := h.1
  by_contra! hu2
  have he : K ∙ p = U := by
    have h₁ : K ∙ p ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)
    apply Submodule.eq_of_le_of_finrank_eq h₁
    have h₂ := Submodule.finrank_mono h₁
    rw [finrank_span_singleton hn] at h₂ ⊢
    omega
  have hunit : IsUnit p := h.2 _ fun f hf => by
    rw [← he, Submodule.mem_span_singleton] at hf
    obtain ⟨c,rfl⟩ := hf
    rw [← C_mul']
    exact dvd_mul_left p _
  have := natDegree_eq_zero_of_isUnit hunit
  omega

end RectangularRank

end

/-! Ranks and leading terms of a rectangular family with two linear shifts. -/

noncomputable section
namespace RectangularRank

open Polynomial Finset Module

variable {K : Type*} [Field K]

variable {V : Type*} [AddCommGroup V] [Module K V] {f : ℕ → ℕ → V}
  {s t : V →ₗ[K] V} {a b i : ℕ}

/-- Columns with first index below i and second index at most b. -/
def rect (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (f : ℕ → ℕ → V) (i b : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ r j, r < i ∧ j ≤ b ∧ f r j = v}

/-- Linear combinations along one column of the rectangle. -/
def row (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (f : ℕ → ℕ → V) (i b : ℕ) : K[X] →ₗ[K] V :=
  ∑ j ∈ range (b+1), (lcoeff K j).smulRight (f i j)

/-- Leading coefficients of relations, as polynomials in the second variable. -/
def edge (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (f : ℕ → ℕ → V) (i b : ℕ) : Submodule K K[X] :=
  forms K b ⊓ (rect K f i b).comap (row K f i b)

theorem row_apply (p : K[X]) :
    row K f i b p = ∑ j ∈ range (b+1), p.coeff j • f i j := by
  simp [row, LinearMap.sum_apply]

theorem row_power {j : ℕ} (hj : j ≤ b) : row K f i b (X^j) = f i j := by
  rw [row_apply, sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp
  · intro m _ h
    simp [coeff_X_pow, h]

theorem edge_iff {p : K[X]} :
    p ∈ edge K f i b ↔ p.natDegree ≤ b ∧ row K f i b p ∈ rect K f i b :=
  Submodule.mem_inf.trans (and_congr form_iff Submodule.mem_comap)

theorem edge_bound : edge K f i b ≤ forms K b := inf_le_left

theorem in_rect {j r : ℕ} (hr : r < i) (hj : j ≤ b) :
    f r j ∈ rect K f i b := Submodule.subset_span ⟨_,_,hr,hj,rfl⟩

theorem rect_le {Q : Submodule K V} :
    rect K f i b ≤ Q ↔ ∀ r j, r < i → j ≤ b → f r j ∈ Q := by
  rw [rect, Submodule.span_le]
  exact ⟨fun h _ _ hr hj => h ⟨_,_,hr,hj,rfl⟩,
    by rintro h _ ⟨r,j,hr,hj,rfl⟩; exact h r j hr hj⟩

theorem rect_mono {j c : ℕ} (hi : i ≤ j) (hb : b ≤ c) :
    rect K f i b ≤ rect K f j c :=
  rect_le.mpr fun _ _ h k => in_rect (h.trans_le hi) (k.trans hb)

theorem edge_mono (hs : ∀ r j, s (f r j) = f (r+1) j) {j : ℕ} (h : i ≤ j) :
    edge K f i b ≤ edge K f j b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    apply ih.trans
    have lift : rect K f j b ≤ (rect K f (j+1) b).comap s := by
      apply rect_le.mpr
      intro r m hr hm
      rw [Submodule.mem_comap, hs]
      exact in_rect (by omega) hm
    intro p hp
    rw [edge_iff] at hp ⊢
    have hh := Submodule.mem_comap.mp (lift hp.2)
    exact ⟨hp.1, by simpa only [row_apply, map_sum, map_smul, hs] using hh⟩

theorem edge_widen : edge K f i b ≤ edge K f i (b+1) := by
  intro p hp
  rw [edge_iff] at hp ⊢
  refine ⟨hp.1.trans (Nat.le_succ _), ?_⟩
  have hz := coeff_eq_zero_of_natDegree_lt (show p.natDegree < b+1 by omega)
  rw [row_apply, sum_range_succ, hz, zero_smul, add_zero, ← row_apply]
  exact rect_mono le_rfl (Nat.le_succ _) hp.2

theorem edge_shift (ht : ∀ r j, t (f r j) = f r (j+1)) :
    ∀ p ∈ edge K f i b, X*p ∈ edge K f i (b+1) := by
  have lift : rect K f i b ≤ (rect K f i (b+1)).comap t := by
    apply rect_le.mpr
    intro r m hr hm
    rw [Submodule.mem_comap, ht]
    exact in_rect hr (by omega)
  intro p hp
  rw [edge_iff] at hp ⊢
  refine ⟨?_,?_⟩
  · by_cases h0 : p = 0
    · simp [h0]
    rw [natDegree_X_mul h0]
    exact Nat.succ_le_succ hp.1
  have hh := Submodule.mem_comap.mp (lift hp.2)
  rw [row_apply, sum_range_succ']
  simpa only [row_apply, map_sum, map_smul, ht, coeff_X_mul, coeff_X_mul_zero,
    zero_smul, add_zero] using hh

theorem rect_rank [FiniteDimensional K V] :
    finrank K (rect K f (i+1) b) + finrank K (edge K f i b) =
      finrank K (rect K f i b) + (b+1) := by
  let := forms_finite K b
  let T : (rect K f i b × forms K b) →ₗ[K] V :=
    (rect K f i b).subtype.coprod ((row K f i b).comp (forms K b).subtype)
  have app (x : rect K f i b × forms K b) : T x = x.1.val + row K f i b x.2.val := rfl
  have hr : LinearMap.range T = rect K f (i+1) b := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [app, row_apply]
      refine Submodule.add_mem _ (rect_mono (Nat.le_succ _) le_rfl x.1.2) ?_
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (in_rect (Nat.lt_succ_self _) (Nat.le_of_lt_succ (mem_range.mp hj)))
    apply rect_le.mpr
    intro r j hr hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl|hlt
    · have hdeg : (X:K[X])^j ∈ forms K b := form_iff.mpr (by simpa)
      exact ⟨(0,⟨_,hdeg⟩),by rw [app]; change 0 + row K f r b (X^j) = _; rw [row_power hj, zero_add]⟩
    · exact ⟨(⟨_,in_rect hlt hj⟩,0),by rw [app]; change _ + row K f i b 0 = _; rw [map_zero,add_zero]⟩
  let g : LinearMap.ker T →ₗ[K] K[X] :=
    (forms K b).subtype.comp ((LinearMap.snd K (rect K f i b) (forms K b)).comp
      (LinearMap.ker T).subtype)
  have hg (x : LinearMap.ker T) : g x = x.val.2.val := rfl
  have null (x : LinearMap.ker T) : x.val.1.val + row K f i b (g x) = 0 :=
    LinearMap.mem_ker.mp x.property
  have inj : Function.Injective g := by
    intro x y e
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact add_right_cancel ((null x).trans (by rw [e]; exact (null y).symm))
    exact Subtype.ext e
  have eq : LinearMap.range g = edge K f i b := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      refine ⟨x.val.2.2,Submodule.mem_comap.mpr ?_⟩
      rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans (null x))]
      exact Submodule.neg_mem _ x.val.1.2
    intro p hp
    let x : rect K f i b × forms K b :=
      (⟨-row K f i b p, Submodule.neg_mem _ (edge_iff.mp hp).2⟩, ⟨p,hp.1⟩)
    have hn : x ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker,app]
      exact neg_add_cancel _
    exact ⟨⟨x,hn⟩,rfl⟩
  rw [← hr, ← eq, LinearMap.finrank_range_of_inj inj, T.finrank_range_add_finrank_ker,
    Module.finrank_prod, forms_rank]

end RectangularRank

end
