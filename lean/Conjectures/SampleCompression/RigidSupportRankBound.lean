import Mathlib

/- Finite positive correction with fixed message masses. The samples may
   have different lengths. No decoder receives a length or a side bit.
   The terminology column refers to a pair (message, prediction). -/
namespace SCRepairPI2
open Finset
open scoped Classical
noncomputable section
variable {I S T : Type} [Fintype I] [Fintype T]
def supp (p : I → ℝ) : Finset I := univ.filter (fun i => 0 < p i)
@[simp] theorem in_supp {p : I → ℝ} {i : I} : i ∈ supp p ↔ 0 < p i := by simp [supp]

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

/-- Rows in B detect all score changes of samples not yet fixed.
    It suffices to take a basis modulo the message-mass rows. -/
def detects (g : I → T) (A : S → I → ℝ) (p : I → ℝ) (B : Finset S) : Prop :=
  ∀ v : I → ℝ, (∀ i, v i ≠ 0 → 0 < p i) → (∀ t, mass g v t = 0) →
    (∀ b ∈ B, score A v b = 0) → ∀ s, ¬fixed g A p s → score A v s = 0

theorem rank_bound (h : rigid g A p) {B : Finset S} (hd : detects g A p B) :
    (supp p).card ≤ Fintype.card T + B.card := by
  let col : ↥(supp p) → T ⊕ ↥B → ℝ :=
    fun i => Sum.elim (fun t => if g i.val = t then 1 else 0) (fun s => A s.val i.val)
  have lin : LinearIndependent ℝ col := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu
    let v : I → ℝ := fun i => if hi : i ∈ supp p then u ⟨i,hi⟩ else 0
    have hv : ∀ i, v i ≠ 0 → 0 < p i := by
      intro i ne
      by_contra bad
      exact ne (dite_eq_right (fun h => bad (in_supp.mp h)))
    have lift (f : I → ℝ) : ∑ i, f i * v i = ∑ i : ↥(supp p), f i.val * u i := by
      rw [← sum_subset (subset_univ (supp p)) (f:=fun i => f i * v i) (by
        intro x _ hx
        simp only [v,dite_eq_right hx,mul_zero])]
      rw [sum_subtype (supp p) (fun x => Iff.rfl : ∀ x, x ∈ supp p ↔ x ∈ supp p) (fun i => f i * v i)]
      apply sum_congr rfl
      intro i _
      simp only [v,dite_eq_left i.property]
    have hm : ∀ t, mass g v t = 0 := by
      intro t
      have e := congrFun hu (Sum.inl t)
      rw [show mass g v t = ∑ i, (if g i = t then (1:ℝ) else 0) * v i by
            simp [mass,ite_mul],lift]
      simpa [Finset.sum_apply,col,smul_eq_mul,mul_comm] using e
    have hs : ∀ b ∈ B, score A v b = 0 := by
      intro b hb
      have e := congrFun hu (Sum.inr ⟨b,hb⟩)
      unfold score
      rw [lift]
      simpa [Finset.sum_apply,col,smul_eq_mul,mul_comm] using e
    intro i
    simpa only [v,dite_eq_left i.property] using h v hv hm (hd v hv hm hs) i.val
  have e := lin.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at e
  exact e
end
end SCRepairPI2

theorem Conjectures.SampleCompression.RigidSupportRankBound : (by
  classical
  exact ∀ (I S T : Type) [Fintype I] [Fintype S] [Fintype T]
    (g : I → T) (A : S → I → ℝ) (p : I → ℝ) (B : Finset S),
    let supp := fun p : I → ℝ => Finset.univ.filter fun i => 0 < p i
    let mass := fun (p : I → ℝ) (t : T) => ∑ i, if g i = t then p i else 0
    let score := fun (p : I → ℝ) (s : S) => ∑ i, A s i * p i
    let fixed := fun (p : I → ℝ) (s : S) => ∃ t, ∀ i ∈ supp p, g i = t → A s i = 1
    let rigid := fun p : I → ℝ => ∀ v : I → ℝ, (∀ i, v i ≠ 0 → 0 < p i) →
      (∀ t, mass v t = 0) → (∀ s, ¬fixed p s → score v s = 0) → ∀ i, v i = 0
    let detects := fun (q : I → ℝ) (B : Finset S) =>
      ∀ v : I → ℝ, (∀ i, v i ≠ 0 → 0 < q i) → (∀ t, mass v t = 0) →
        (∀ s ∈ B, score v s = 0) → ∀ s, ¬fixed q s → score v s = 0
    rigid p → detects p B → (supp p).card ≤ Fintype.card T + B.card) := by
  classical
  intro I S T _ _ _ g A p B
  exact SCRepairPI2.rank_bound (g:=g) (A:=A) (p:=p) (B:=B)
