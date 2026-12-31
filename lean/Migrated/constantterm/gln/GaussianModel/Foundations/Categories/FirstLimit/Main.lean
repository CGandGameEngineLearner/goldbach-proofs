-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Categories.FirstLimit.VaryingDiagonalArgument

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge
variable {Z : Flow} {F : Family Z} {μ : ℝ}

theorem familiesHaveLimits : FamiliesHaveLimits := fun Z F ξ Λ _ ⟨c, h⟩ z =>
  (Λ.exists_to (F := F.copies.tame ξ) (tendsto_const_nhds (x := c * Z.exp z)) (.of_forall fun n =>
    (div_le_iff₀ (ξ n).exp_pos).2 ((h (z * Z.real (ξ n))).trans_eq (by simp [mul_assoc])))).imp fun _ h => ⟨h.1, h.2.1⟩

def Family.Low (F : Family Z) (μ : ℝ) : Prop :=
  ∀ δ > 0, ∀ s : Finset ℤ, ∃ ξ : ℤ, ∀ x ∈ s, HasNearbySubobjectOfBoundedHeight (auxiliaryTransform (F.A (Z.real (x + ξ)))) (x + ξ) 0 μ δ

theorem Family.Low.of_limit {G : F.RescaledLimit} (h : G.family.Low μ) (i : ∀ n, ∃ k : ℤ, k = G.ξ n) : F.Low μ := fun δ p s => by
  obtain ⟨ξ, h⟩ := h δ p s
  obtain ⟨n, h⟩ := (s.eventually_all.2 fun x m => (G.to_A _).sum.eventually_hasNearbySubobjectOfBoundedHeight (h x m)).exists
  obtain ⟨k, e⟩ := i n
  exact ⟨ξ + k, fun x m => by rw [Int.cast_add, e, ← add_assoc, Z.real_add]; exact h x m⟩

theorem Family.Low.exists_limit (h : F.Low μ) (ex : LimitsExist) (sub : ∀ z, IsSubbundle (F.A z)) (b : ∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z) :
    ∃ G : F.RescaledLimit, (∀ n, ∃ k : ℤ, k = G.ξ n) ∧
      ∀ (L : Lin) [World L] (K : Completion G.family.C L) (s h) (x : ℤ), ht ((K.family s h).A (Z.real x)) ≤ μ * Real.exp x := by
  obtain ⟨ξ, k⟩ := exists_diagonal (I := ℕ) (l := hyperfilter ℕ) (A := fun _ => ℤ)
    (p := fun (c : ℤ × ℕ) _ ξ => HasNearbySubobjectOfBoundedHeight (auxiliaryTransform (F.A (Z.real (c.1 + ξ)))) (c.1 + ξ) 0 μ (1 / (c.2 + 1))) fun s => .of_forall fun _ =>
      (h (1 / ((s.sup Prod.snd : ℕ) + 1)) (by positivity) (s.image Prod.fst)).imp fun ξ h c m =>
        have l := Nat.one_div_le_one_div (α := ℝ) (s.le_sup (f := Prod.snd) m)
        (h _ (s.mem_image_of_mem _ m)).mono l (by linarith) (by linarith)
  obtain ⟨Λ⟩ := ex (fun _ => F.C) (ξ ·)
  choose A s t using familiesHaveLimits Z F _ Λ sub b
  refine ⟨⟨_, Λ, Λ.constant _, A, s, t⟩, fun _ => ⟨_, rfl⟩, fun L _ K s h x => ?_⟩
  obtain ⟨Q, X, q, d, g⟩ := (t (Z.real x)).sum.exists_spectator (x := x) (r := 0) (c := μ) fun δ p =>
    let ⟨j, l⟩ := exists_nat_one_div_lt p; (k (x, j)).mono fun n h => Z.real_add .. ▸ h.mono l.le (by simpa using l.le) (by simpa using l.le)
  obtain ⟨-, Y, -, d', g'⟩ := K.exists_placed (l := [(s, ⟨_, h⟩)]) (by simp) (MonoidalCategory.rightUnitor _).inv q X (auxiliaryTransform (A (Z.real x)))
  exact (congrArg ht (dist_le_zero.1 (d'.trans_le d))).ge.trans (g'.trans g)

end GaussianFoundations.Cat
