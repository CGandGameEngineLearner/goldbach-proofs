import Conjectures.TriangleLogSaving.Gc06.Arena
import Conjectures.TriangleLogSaving.Gc06.Products

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Shift residual as in our GQ03 Lag, from GQ10, GQ05, GL06 and GR05.
open Finset
open scoped Classical
noncomputable section
namespace TileC
open Crown

private lemma extractSum (E : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ z, w z ≠ 0 → z ∈ E)
    (F : Finset ℤ) (a : ℤ) :
    (∑ z ∈ E, ii F (z-a) * w z) = ∑ x ∈ F, w (x+a) := by
  let T := F.image (fun x => x+a)
  have eq : ∀ z, z ∈ T ↔ z-a ∈ F := by
    intro z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      simpa using hx
    · exact fun hz => mem_image.mpr ⟨z-a,hz,sub_add_cancel _ _⟩
  calc
    _ = ∑ z ∈ E ∪ T, ii F (z-a) * w z := by
      refine sum_subset subset_union_left fun z _ he => ?_
      exact mul_eq_zero_of_right _ (by_contra fun h => he (hw z h))
    _ = ∑ z ∈ T, ii F (z-a) * w z := by
      symm
      refine sum_subset subset_union_right fun z _ ht => ?_
      simp [ii,mt (eq z).mpr ht]
    _ = _ := by
      unfold T
      rw [sum_image (by intro x _ y _ e; exact add_right_cancel e)]
      exact sum_congr rfl fun x hx => by simp [ii,hx]

private lemma signedSumAt (E : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ z, w z ≠ 0 → z ∈ E)
    (F C : Finset ℤ) (d : ℤ) :
    (∑ z ∈ E, (∑ x ∈ C, ii F (z-d-x)) * w z) =
      ∑ y ∈ F, ∑ x ∈ C, w (x+(d+y)) := by
  simp only [sum_mul]
  rw [sum_comm, sum_comm (s := F)]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [sub_sub,extractSum E w hw F]
  exact sum_congr rfl fun y _ => congrArg w (by omega)

private lemma seedInv {k : ℕ} {s : Ix k → ℤ} (h : UnitS s) (x : ℤ)
    (hx : x ∈ seed s) : -x ∈ seed s := by
  rw [(basisOK h).2.2] at hx ⊢
  obtain ⟨η,_,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨fun i => !η i,mem_univ _,?_⟩
  unfold slab
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by cases e : η i <;> simp [bit,e]

private lemma cancelResidual (B A : Finset ℤ) (hb : B.Nonempty)
    (F : ℤ → ℝ) (sup : ∀ t, F t ≠ 0 → t ∈ A)
    (h : ∀ d, (∑ x ∈ B, (F (d+x) - F (-(d+x)))) = 0) :
    ∀ d, F d = F (-d) := by
  let g := fun d => F d - F (-d)
  let T := (A ∪ A.image Neg.neg).filter fun t => g t ≠ 0
  have mem (t : ℤ) (ht : g t ≠ 0) : t ∈ T := by
    refine mem_filter.mpr ⟨?_,ht⟩
    by_cases hf : F t = 0
    · exact mem_union_right _ (mem_image.mpr ⟨-t,sup _ (by
        intro he
        exact ht (by simp [g,hf,he])),neg_neg _⟩)
    exact mem_union_left _ (sup _ hf)
  intro d
  by_contra hd
  have hne : T.Nonempty := ⟨d,mem d (sub_ne_zero.mpr hd)⟩
  let t := T.max' hne
  let b := B.min' hb
  have ht : g t ≠ 0 := (mem_filter.mp (T.max'_mem hne)).2
  have he : (∑ x ∈ B, g (t-b+x)) = 0 := h (t-b)
  rw [sum_eq_single_of_mem b (B.min'_mem hb),sub_add_cancel] at he
  · exact ht he
  intro x hx hn
  by_contra hg
  have le : t-b+x ≤ t := T.le_max' _ (mem _ hg)
  have lb : b ≤ x := B.min'_le x hx
  omega

theorem signedLaw {k : ℕ} {v : V k} (h : Dry v) (w : ℤ → ℝ)
    (hw : ∃ E : Finset ℤ, ∀ z, w z ≠ 0 → z ∈ E) :
    sym v.X w ↔ bal v.L v.R w := by
  obtain ⟨E,hE⟩ := hw
  let F := fun d : ℤ => (∑ z ∈ v.L, w (z+d)) - ∑ z ∈ v.R, w (z+d)
  have wideSum (d : ℤ) : (∑ y ∈ v.X, w (y+d)) = ∑ y ∈ seed v.s, F (d+y) := by
    rw [← extractSum E w hE]
    simp only [(products h).1,mark,sig,sub_mul,sum_sub_distrib,signedSumAt E w hE,F]
  have reflSum (d : ℤ) : (∑ y ∈ seed v.s, F (-d+y)) =
      ∑ y ∈ seed v.s, F (-(d+y)) := by
    refine sum_bij (fun y _ => -y) (fun y hy => seedInv h.hs y hy)
      (fun _ _ _ _ e => neg_injective e) ?_ ?_
    · exact fun y hy => ⟨-y,seedInv h.hs y hy,neg_neg _⟩
    exact fun y _ => congrArg F (by omega)
  have hbal : bal v.L v.R w ↔ ∀ d, F d = F (-d) := by
    simp only [bal,F,sub_eq_add_neg]
  rw [hbal]
  have hs : sym v.X w ↔ ∀ d, (∑ x ∈ seed v.s, (F (d+x) - F (-(d+x)))) = 0 := by
    unfold sym
    apply forall_congr'
    intro d
    rw [sum_sub_distrib,sub_eq_zero]
    simp only [sub_eq_add_neg,wideSum,reflSum]
  rw [hs]
  constructor
  · intro hall
    let A := (v.Z ×ˢ E).image fun p => p.2-p.1
    have sup (t : ℤ) (ht : F t ≠ 0) : t ∈ A := by
      by_contra hn
      have zero (x : ℤ) (hx : x ∈ v.Z) : w (x+t) = 0 := by
        by_contra he
        exact hn (mem_image.mpr ⟨(x,x+t),mem_product.mpr ⟨hx,hE _ he⟩,by simp⟩)
      exact ht (by
        unfold F
        rw [sum_eq_zero fun x hx => zero x (mem_union_left _ hx),
          sum_eq_zero fun x hx => zero x (mem_union_right _ hx),sub_zero])
    exact cancelResidual _ A (card_pos.mp (by rw [seedCard h.hs]; positivity)) F sup hall
  intro eq d
  exact sum_eq_zero fun x _ => sub_eq_zero.mpr (eq _)

end TileC
