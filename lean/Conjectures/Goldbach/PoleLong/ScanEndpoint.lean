import Conjectures.Goldbach.PoleLong.ScanDensity

/-! Original pointwise constraints from TH-8002, without changing the
support, weights, or moments. Only the quantifier over cutoffs changes
in the density theorem. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset Filter
open scoped Topology Classical

def taskAt (n : ℕ) : Prop := by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
    let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
    ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
      (∀ p ∈ P, h p * h (n-p) = 0) ∧
      ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
        let F := P.filter (fun p => p%30 = a.val)
        (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k

theorem task_iff (n : ℕ) : taskAt n ↔ GoalAt n := Iff.rfl

theorem task_block {X : ℕ} (hx : 93 ≤ X) :
    (((Icc X (2*X)).filter (fun n => Even n ∧ ¬ taskAt n)).card:ℝ) ≤
      constant * Real.log (2*X)^3 := by
  apply le_trans _ (failures_cubic hx)
  apply Nat.cast_le.mpr
  exact card_le_card (fun n h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)

theorem task_density :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter fun m => taskAt (2*m)).card:ℝ)/N)
      atTop (𝓝 1) := by
  simpa only [task_iff,good] using density_one

theorem window_missed {X H : ℕ} (hx : 93 ≤ X) (hh : H ≤ X) :
    (((Icc X (X+H)).filter fun m => ¬ taskAt (2*m)).card:ℝ) ≤
      constant * Real.log (4*X)^3 := by
  let S := (Icc X (X+H)).filter fun m => ¬ taskAt (2*m)
  have hs : S.image (fun m => 2*m) ⊆ failures (2*X) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hb,he⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
  have hu := card_le_card hs
  rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega)] at hu
  have ht := (Nat.cast_le (α:=ℝ) |>.mpr hu).trans (failures_cubic (by omega))
  rwa [Nat.cast_mul,Nat.cast_ofNat,show 2*(2*(X:ℝ)) = 4*X by ring] at ht

theorem window_exists {X H : ℕ} (hx : 93 ≤ X) (hh : H ≤ X)
    (hl : constant * Real.log (4*X)^3 < H+1) :
    ∃ m ∈ Icc X (X+H), taskAt (2*m) := by
  by_contra! h
  have ht := window_missed hx hh
  rw [filter_true_of_mem h,Nat.card_Icc,show X+H+1-X = H+1 by omega,
    Nat.cast_add,Nat.cast_one] at ht
  exact hl.not_ge ht

end HeckeShadow.Scan
