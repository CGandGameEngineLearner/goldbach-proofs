import Conjectures.OddPerfect.UpwardOrderUnconditional.MDStep

/-! MD (2) for an attained maximum. Unused vertices are outside V. -/
namespace UpwardOrder.MD
open Finset
open scoped Classical
noncomputable section

structure Packing (n : ℕ) (V : Finset ℕ) (f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f V
  image : V.image f = V
  arc : ∀ x ∈ V, x ∈ incoming n (f x)

variable {V : Finset ℕ} {f : ℕ → ℕ} {n D X : ℕ} {S : Finset ℕ}

theorem Packing.next (P : Packing n V f) {x : ℕ} (hx : x ∈ V) : f x ∈ V :=
  P.image ▸ mem_image_of_mem f hx

theorem Packing.sub (P : Packing n V f) : V ⊆ n.primeFactors :=
  fun x hx => (mem_filter.mp (P.arc x hx)).1

theorem Packing.prime (P : Packing n V f) {x : ℕ} (hx : x ∈ V) : x.Prime :=
  Nat.prime_of_mem_primeFactors (P.sub hx)

def marks (n D : ℕ) (V : Finset ℕ) (f : ℕ → ℕ) :=
  V.filter fun x => edge D n x (f x)

def scores (n D : ℕ) : Set ℕ :=
  {m | ∃ V f, Packing n V f ∧ (marks n D V f).card = m}

def maxMarks (n D : ℕ) : ℕ := sSup (scores n D)

theorem scores_bounded (n D : ℕ) : BddAbove (scores n D) := by
  refine ⟨n.primeFactors.card, ?_⟩
  rintro _ ⟨W,g,P,rfl⟩
  exact card_le_card (Subset.trans (filter_subset _ _) P.sub)

theorem score_le (P : Packing n V f) (D : ℕ) : (marks n D V f).card ≤ maxMarks n D :=
  le_csSup (scores_bounded n D) (show _ ∈ scores n D from ⟨V,f,P,rfl⟩)

theorem attained (n D : ℕ) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D := by
  have hne : (scores n D).Nonempty := by
    exact ⟨0, ∅, id, ⟨by simp,by simp,by simp⟩,by simp [marks]⟩
  exact Nat.sSup_mem hne (scores_bounded n D)

theorem md_le_targets (n D : ℕ) : maxMarks n D ≤ (targets D n).card := by
  obtain ⟨V,f,P,he⟩ := attained n D
  rw [← he, ← card_image_iff.mpr (P.inj.mono (show ↑(marks n D V f) ⊆ (V : Set ℕ)
    from fun _ h => (mem_filter.mp h).1))]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨P.sub (P.next h),x,h'⟩

def flagged (n : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) : Prop :=
  Odd (n.factorization x) ∨ heavy S x (f x)

def largeRows (n : ℕ) (S V : Finset ℕ) (f : ℕ → ℕ) :=
  V.filter fun x => Even (n.factorization x) ∧ heavy S x (f x)

def drops (n : ℕ) (S V : Finset ℕ) (f : ℕ → ℕ) :=
  ∑ x ∈ V with flagged n S f x, fall x (f x)

def tiny (X : ℕ) : ℝ := X * price X 2

theorem tiny_charge (P : Packing n V f) (X : ℕ) :
    (∑ x ∈ V with x < X, price x (f x)) ≤ tiny X := by
  have hcard : (V.filter (· < X)).card ≤ X :=
    (card_le_card (show V.filter (· < X) ⊆ range X from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  calc
    _ ≤ ∑ _x ∈ V with _x < X, price X 2 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hv,hlt⟩ := mem_filter.mp hx
      have h1 : height x ≤ height X :=
        Real.log_le_log (Lpos (P.prime hv).one_lt) (Lmono (P.prime hv).pos hlt.le)
      have h2 : height 2 ≤ height (f x) :=
        Real.log_le_log (Lpos (by decide : 1 < 2))
          (Lmono (by decide) (P.prime (P.next hv)).two_le)
      have h3 : fall x (f x) ≤ fall X 2 :=
        max_le_max le_rfl (sub_le_sub h1 h2)
      unfold price
      linarith
    _ ≤ tiny X := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (_ : ℝ) ≤ (X : ℝ))
        (price_pos X 2)

theorem pack_charge (P : Packing n V f)
    (hX : 16 ≤ X) (hs : Single S X) (hp : Separate S X) :
    (V.card : ℝ) ≤ tiny X + (∑ x ∈ V with flagged n S f x, price x (f x)) := by
  let B (x : ℕ) := x < X ∨ flagged n S f x
  have reduce (x : ℕ) (h : ¬ B x) (hf : ¬ fast x (f x)) :
      X ≤ x ∧ Even (n.factorization x) ∧ Slow S x (f x) := by
    simp only [B, flagged, not_or, not_lt, Nat.not_odd_iff_even] at h
    exact ⟨h.1,h.2.1,hf,le_of_not_gt (fun ht => h.2.2 ⟨hf,ht⟩)⟩
  have lift (x : ℕ) (hx : x ∈ V) (h : ¬ B x) (hf : ¬ fast x (f x)) :
      998 * L x ≤ 1000 * L (f x) ∧ (B (f x) ∨ fast (f x) (f (f x))) := by
    obtain ⟨h0,h1,h2⟩ := reduce x h hf
    have hy := P.next hx
    refine ⟨(slow_arithmetic hs hX h0 (P.arc x hx) (P.prime hy) h1 h2).2.1,?_⟩
    by_contra hbad
    obtain ⟨h3,h4,h5⟩ := reduce (f x) (not_or.mp hbad).1 (not_or.mp hbad).2
    exact no_adjacent hs hp hX h0 h3 (P.arc x hx) (P.arc _ hy)
      (P.prime (P.next hy)) h1 h4 h2 h5
  refine (cyclic_charge B P.inj P.image (fun _ h => (P.prime h).one_lt) lift).trans ?_
  refine le_trans ?_ (add_le_add (tiny_charge P X) (le_refl (∑ x ∈ V with flagged n S f x, price x (f x))))
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold B
  by_cases a : x < X <;> by_cases b : flagged n S f x <;>
    simp [a,b,price_pos]

theorem pack_bound (ho : Odd n) (hn : n.Perfect) (P : Packing n V f)
    (hX : 16 ≤ X) (hs : Single S X) (hp : Separate S X) :
    (V.card : ℝ) ≤ tiny X + 3 + 3 * (largeRows n S V f).card + 340 * drops n S V f := by
  let A := n.primeFactors.filter (fun x => Odd (n.factorization x))
  have sub : V.filter (flagged n S f) ⊆ A ∪ largeRows n S V f := by
    intro x hx
    obtain ⟨h,hf⟩ := mem_filter.mp hx
    by_cases he : Odd (n.factorization x)
    · exact mem_union_left _ (mem_filter.mpr ⟨P.sub h,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,Nat.not_odd_iff_even.mp he,hf.resolve_left he⟩)
  have card : (V.filter (flagged n S f)).card ≤ 1 + (largeRows n S V f).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (odd_exponent_count ho hn) _))
  have cast : ((V.filter (flagged n S f)).card : ℝ) ≤ 1 + (largeRows n S V f).card :=
    by exact_mod_cast card
  have h := pack_charge P hX hs hp
  rw [price_total] at h
  unfold drops
  linarith

theorem md_bound (D : ℕ) (ho : Odd n) (hn : n.Perfect) (hX : 16 ≤ X)
    (hs : Single S X) (hp : Separate S X) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny X + 3 + 3 * (largeRows n S V f).card + 340 * drops n S V f := by
  obtain ⟨V,f,P,he⟩ := attained n D
  refine ⟨V,f,P,he,?_⟩
  have hc : maxMarks n D ≤ V.card := he ▸ card_le_card (filter_subset _ _)
  exact le_trans (by exact_mod_cast hc : (maxMarks n D : ℝ) ≤ (V.card : ℝ))
    (pack_bound ho hn P hX hs hp)

theorem md_bound_empty (D : ℕ) (ho : Odd n) (hn : n.Perfect) :
    ∃ V f, Packing n V f ∧ (marks n D V f).card = maxMarks n D ∧
      (maxMarks n D : ℝ) ≤ tiny 16 + 3 + 3 * (largeRows n ∅ V f).card + 340 * drops n ∅ V f :=
  md_bound D ho hn le_rfl empty_inputs.1 empty_inputs.2

end
end UpwardOrder.MD
#print axioms UpwardOrder.MD.score_le
#print axioms UpwardOrder.MD.attained
#print axioms UpwardOrder.MD.md_le_targets
#print axioms UpwardOrder.MD.pack_charge
#print axioms UpwardOrder.MD.pack_bound
#print axioms UpwardOrder.MD.md_bound
#print axioms UpwardOrder.MD.md_bound_empty
