import Integrated146
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)
local notation "d2" => Integration.diagonal
local notation "P1" => SplitPoints 1 ℂ
local notation "S1" => modes ℂ 1

theorem adj_prod {H : Square m} {a b : RankOne} (ha : adjointAt φ H a)
    (hb : adjointAt φ H b) : adjointAt φ H (a*b) := by
  unfold adjointAt at *
  rw [dagger_mul,map_mul,map_mul,Units.val_mul,Units.val_mul,star_mul,
    Matrix.mul_assoc,ha,← Matrix.mul_assoc,hb,Matrix.mul_assoc]

def three : Set RankOne := {s | s = leftRot ∨ s = rightRot ∨ s = d2 Reynolds.rotation}

theorem three_ok (s : RankOne) (hs : s ∈ three) : s ∈ compactRank := by
  rcases hs with rfl|rfl|rfl
  · exact left_ok
  · exact right_ok
  simpa using diag_lattice 1

theorem three_adj (H : Square m) (hp : polynomialRoots φ)
    (h : ∀ s ∈ three, φ s ∈ isometries H) : adjointAt φ H (elementary 1) := by
  have hd := adj_diagonal φ H hp (h _ (Or.inr (Or.inr rfl)))
  have hl := rotated_adj φ H _ left_ok (h _ (Or.inl rfl))
  have hr := rotated_adj φ H _ right_ok (h _ (Or.inr (Or.inl rfl)))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((1 : ℂ) / (7/12)) (by decide : 0 < 2)
  have hn : z ≠ 0 := by intro e;rw [e] at hz;norm_num at hz
  let a := Units.mk0 z hn
  have he : d2 a * Integration.upper (7/12) * (d2 a)⁻¹ = elementary 1 := by
    rw [diagUpper]
    change Integration.upper (z^2 * _) = _
    rw [hz,div_mul_cancel₀ _ (by norm_num : (7/12 : ℂ) ≠ 0)]
    rfl
  rw [← he,← map_inv,← boost]
  exact adj_prod φ (adj_prod φ (hd _) (adj_prod φ (adj_prod φ hl (hd _)) hr)) (hd _)

#print axioms three_adj
