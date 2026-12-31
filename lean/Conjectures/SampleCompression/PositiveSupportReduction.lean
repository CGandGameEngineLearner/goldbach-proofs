import Mathlib

/- Finite positive correction with fixed message masses. The samples may
   have different lengths. No decoder receives a length or a side bit.
   The terminology column refers to a pair (message, prediction). -/
namespace SCRepairPI1
open Finset
open scoped Classical
noncomputable section
variable {I S T : Type} [Fintype I] [Fintype T]
def supp (p : I → ℝ) : Finset I := univ.filter (fun i => 0 < p i)
@[simp] theorem in_supp {p : I → ℝ} {i : I} : i ∈ supp p ↔ 0 < p i := by simp [supp]

/-- Move along an invisible direction until a positive coordinate vanishes. -/
theorem boundary {p v : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hv : ∀ i, v i ≠ 0 → 0 < p i) (nz : ∃ i, v i ≠ 0) :
    ∃ r : ℝ, (∀ i, 0 ≤ p i + r * v i) ∧
      supp (fun i => p i + r * v i) ⊂ supp p := by
  have step (w : I → ℝ) (ok : ∀ i, w i ≠ 0 → 0 < p i) (pos : ∃ i, 0 < w i) :
      ∃ r : ℝ, (∀ i, 0 ≤ p i - r * w i) ∧
        supp (fun i => p i - r * w i) ⊂ supp p := by
    obtain ⟨i,hi⟩ := pos
    obtain ⟨j,hj,least⟩ := exists_min_image (supp w) (fun i => p i / w i)
      ⟨i,in_supp.mpr hi⟩
    have h := in_supp.mp hj
    have posj := ok j h.ne'
    have hr := div_pos posj h
    refine ⟨p j / w j,?_,?_,?_⟩
    · intro a
      apply sub_nonneg.mpr
      by_cases ha : 0 < w a
      · exact (le_div_iff₀ ha).mp (least a (in_supp.mpr ha))
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp ha)) (hp a)
    · intro a ha
      by_cases hw : w a = 0
      · simpa [hw] using ha
      · exact in_supp.mpr (ok a hw)
    · intro sub
      have ht := in_supp.mp (sub (in_supp.mpr posj))
      simp [div_mul_cancel₀ _ h.ne'] at ht
  obtain ⟨i,hi⟩ := nz
  rcases lt_or_gt_of_ne hi with h|h
  · obtain ⟨r,hr,hs⟩ := step (fun j => -v j) (by simpa using hv) ⟨i,neg_pos.mpr h⟩
    exact ⟨r,by simpa using hr,by simpa using hs⟩
  · obtain ⟨r,hr,hs⟩ := step v hv ⟨i,h⟩
    exact ⟨-r,by simpa [sub_eq_add_neg] using hr,by simpa [sub_eq_add_neg] using hs⟩

def mass (g : I → T) (p : I → ℝ) (t : T) := ∑ i, if g i = t then p i else 0
def score (A : S → I → ℝ) (p : I → ℝ) (s : S) := ∑ i, A s i * p i
def fixed (g : I → T) (A : S → I → ℝ) (p : I → ℝ) (s : S) : Prop :=
  ∃ t, ∀ i ∈ supp p, g i = t → A s i = 1
def good (g : I → T) (A : S → I → ℝ) (L : S → ℝ) (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ t, mass g p t = 1) ∧ ∀ s, fixed g A p s ∨ L s ≤ score A p s
def rigid (g : I → T) (A : S → I → ℝ) (p : I → ℝ) : Prop :=
  ∀ v : I → ℝ, (∀ i, v i ≠ 0 → 0 < p i) → (∀ t, mass g v t = 0) →
    (∀ s, ¬fixed g A p s → score A v s = 0) → ∀ i, v i = 0
variable {g : I → T} {A : S → I → ℝ} {L : S → ℝ} {p : I → ℝ}

omit [Fintype T] in
theorem reduce (ok : good g A L p) :
    ∃ q, good g A L q ∧ supp q ⊆ supp p ∧ rigid g A q := by
  let P := fun n : ℕ => ∃ q, good g A L q ∧ supp q ⊆ supp p ∧ (supp q).card = n
  have ex : ∃ n, P n := ⟨_,p,ok,Subset.refl _,rfl⟩
  obtain ⟨q,hq,hsub,he⟩ := Nat.find_spec ex
  refine ⟨q,hq,hsub,?_⟩
  intro v hv hm hs
  by_contra! bad
  obtain ⟨r,nn,sm⟩ := boundary hq.1 hv bad
  let w := fun i => q i + r * v i
  have gw : good g A L w := by
    refine ⟨nn,?_,?_⟩
    · intro t
      calc
        mass g w t = mass g q t + r * mass g v t := by
          unfold mass
          rw [mul_sum,← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          by_cases h : g i = t <;> simp [h,w]
        _ = 1 := by rw [hm, hq.2.1]; ring
    · intro s
      by_cases h : fixed g A q s
      · obtain ⟨t,ht⟩ := h
        exact .inl ⟨t,fun i hi => ht i (sm.1 hi)⟩
      · right
        have eq : score A w s = score A q s + r * score A v s := by
          unfold score
          rw [mul_sum,←sum_add_distrib]
          apply sum_congr rfl
          intro i _
          dsimp [w]
          ring
        rw [eq,hs s h,mul_zero,add_zero]
        exact (hq.2.2 s).resolve_left h
  have lower : Nat.find ex ≤ (supp w).card :=
    Nat.find_min' ex ⟨w,gw,Subset.trans sm.1 hsub,rfl⟩
  exact (not_lt_of_ge (lower))
    (he ▸ card_lt_card sm : (supp w).card < Nat.find ex)
end
end SCRepairPI1

theorem Conjectures.SampleCompression.PositiveSupportReduction : (by
  classical
  exact ∀ (I S T : Type) [Fintype I] [Fintype S] [Fintype T]
    (g : I → T) (A : S → I → ℝ) (L : S → ℝ) (p : I → ℝ),
    let supp := fun p : I → ℝ => Finset.univ.filter fun i => 0 < p i
    let mass := fun (p : I → ℝ) (t : T) => ∑ i, if g i = t then p i else 0
    let score := fun (p : I → ℝ) (s : S) => ∑ i, A s i * p i
    let fixed := fun (p : I → ℝ) (s : S) => ∃ t, ∀ i ∈ supp p, g i = t → A s i = 1
    let good := fun p : I → ℝ => (∀ i, 0 ≤ p i) ∧ (∀ t, mass p t = 1) ∧
      ∀ s, fixed p s ∨ L s ≤ score p s
    let rigid := fun p : I → ℝ => ∀ v : I → ℝ, (∀ i, v i ≠ 0 → 0 < p i) →
      (∀ t, mass v t = 0) → (∀ s, ¬fixed p s → score v s = 0) → ∀ i, v i = 0
    good p → ∃ q, good q ∧ supp q ⊆ supp p ∧ rigid q) := by
  classical
  intro I S T _ _ _ g A L p
  exact SCRepairPI1.reduce (g:=g) (A:=A) (L:=L) (p:=p)
