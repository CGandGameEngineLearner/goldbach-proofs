import New.Derivatives.Sharpness.LeastValuation

/-!
# Products of series in disjoint blocks of variables

The analogue of `New.coeff_prod_rename_copyEmbedding` for a partition of the variables into blocks
(for instance the classes of marks with a common Frobenius return word) instead of copies.

* `New.blockExponent`, `New.blockExponent_apply`: the exponent whose part in the block `j` is `α j`.
* `New.coeff_prod_rename_blocks`: the coefficient at `blockExponent ι α` of a product of series,
  each in the variables of its own block, is the product of the coefficients at the `α j`.
* `New.exists_prod_coeff_ge_of_blocks`: allocations over `n` copies found block by block combine:
  if in each block `j` some `α : Fin n → _` with `∑ idx, α idx = η j` has
  `p ^ (-V j) ≤ ∏ idx, ‖coeff (α idx) (F j idx)‖`, then for the products
  `∏ j, rename (ι j) (F j idx)` some allocation of `blockExponent ι η` has the bound with `∑ j, V j`.

* `New.blockExponent_fiber`: for the fibres of a map `g : X → J` as blocks, the exponent assembled
  from the restrictions of `η` to the fibres is `η`.

This is the lemma that lets the residual block of the small-prime assembly
(`New.AllPrimeSharpness.SmallPrimeChartData.exists_residual`) be proved with one cyclic chart per
class of marks instead of one cyclic chart for all marks.
-/

open Finset MvPowerSeries Finsupp

namespace New

section blocks

variable {X R J : Type} [CommRing R] [Fintype J] [DecidableEq J] {Y : J → Type}

/-- The exponent in the variables `X` whose part in the block `j` (embedded by `ι j`) is `α j`. -/
noncomputable def blockExponent (ι : ∀ j, Y j ↪ X) (α : ∀ j, Y j →₀ ℕ) : X →₀ ℕ :=
  ∑ j : J, (α j).embDomain (ι j)

omit [DecidableEq J] in
/-- The part of `blockExponent ι α` in the block `j` is `α j`, when the blocks are disjoint. -/
lemma blockExponent_apply (ι : ∀ j, Y j ↪ X)
    (hι : ∀ (j j' : J) (y : Y j) (y' : Y j'), ι j y = ι j' y' → j = j')
    (α : ∀ j, Y j →₀ ℕ) (j : J) (y : Y j) :
    blockExponent ι α (ι j y) = α j y := by
  rw [blockExponent, finsetSum_apply, sum_eq_single_of_mem j (mem_univ j)]
  · exact embDomain_apply_self (ι j) (α j) y
  · intro j' _ hj'
    refine embDomain_of_notMem_range _ _ _ ?_
    rintro ⟨y', hy'⟩
    exact hj' (hι j' j y' y hy')

/-- The coefficient at `blockExponent ι α` of a product of series, each in the variables of its own
block, is the product of the coefficients at the exponents `α j` of the blocks. -/
lemma coeff_prod_rename_blocks (ι : ∀ j, Y j ↪ X)
    (hι : ∀ (j j' : J) (y : Y j) (y' : Y j'), ι j y = ι j' y' → j = j')
    (α : ∀ j, Y j →₀ ℕ) (Ψ : ∀ j, MvPowerSeries (Y j) R) :
    coeff (blockExponent ι α) (∏ j : J, rename (ι j) (Ψ j)) = ∏ j : J, coeff (α j) (Ψ j) := by
  classical
  let β₀ : J →₀ X →₀ ℕ := equivFunOnFinite.symm fun j ↦ (α j).embDomain (ι j)
  have hβ₀ : β₀ ∈ finsuppAntidiag univ (blockExponent ι α) := by simp [β₀, blockExponent]
  rw [coeff_prod, sum_eq_single_of_mem β₀ hβ₀]
  · simp only [β₀, equivFunOnFinite_symm_apply_apply, coeff_embDomain_rename]
  -- In a nonzero term each exponent `β j` lies in the block `j`, so it is the part `α j`.
  intro β hβ h_ne
  by_contra h_prod
  have h_range (j : J) : β j ∈ Set.range (mapDomain (ι j)) :=
    by_contra fun hj ↦ h_prod (prod_eq_zero (mem_univ j) (coeff_rename_eq_zero _ _ hj))
  choose α' hα' using h_range
  have h_exponent : blockExponent ι α' = blockExponent ι α := by
    simpa [blockExponent, embDomain_eq_mapDomain, hα'] using (mem_finsuppAntidiag.1 hβ).1
  have h_block (j : J) : α' j = α j := by
    ext y
    rw [← blockExponent_apply ι hι α' j y, h_exponent, blockExponent_apply ι hι α j y]
  exact h_ne (Finsupp.ext fun j ↦ by simp [β₀, ← hα', h_block, embDomain_eq_mapDomain])

/-- **Allocations found block by block combine.** For disjoint blocks of variables `ι j : Y j ↪ X`
and series `F j idx` in the variables of the block `j` on `n` copies: if in each block some
allocation `α` of `η j` over the copies has `p ^ (-V j) ≤ ∏ idx, ‖coeff (α idx) (F j idx)‖`, then
some allocation of `blockExponent ι η` has the bound with `∑ j, V j` for the products over the
blocks. -/
theorem exists_prod_coeff_ge_of_blocks {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    (ι : ∀ j, Y j ↪ X)
    (hι : ∀ (j j' : J) (y : Y j) (y' : Y j'), ι j y = ι j' y' → j = j')
    (F : ∀ j, Fin n → MvPowerSeries (Y j) ℂ_[p]) (η : ∀ j, Y j →₀ ℕ) (V : J → ℝ)
    (h : ∀ j, ∃ α : Fin n → Y j →₀ ℕ, ∑ idx, α idx = η j ∧
      (p : ℝ) ^ (-V j) ≤ ∏ idx, ‖coeff (α idx) (F j idx)‖) :
    ∃ α : Fin n → X →₀ ℕ, ∑ idx, α idx = blockExponent ι η ∧
      (p : ℝ) ^ (-∑ j, V j) ≤
        ∏ idx, ‖coeff (α idx) (∏ j : J, rename (ι j) (F j idx))‖ := by
  classical
  choose α hsum hle using h
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  refine ⟨fun idx ↦ blockExponent ι fun j ↦ α j idx, ?_, ?_⟩
  · simp only [blockExponent, embDomain_eq_mapDomain]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hsum j]
    exact (map_sum (Finsupp.mapDomain.addMonoidHom (ι j)) (fun idx ↦ α j idx) Finset.univ).symm
  · simp only [coeff_prod_rename_blocks ι hι, norm_prod]
    rw [Finset.prod_comm, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    exact Finset.prod_le_prod₀ (fun j _ ↦ (Real.rpow_pos_of_pos hp_pos _).le) fun j _ ↦ hle j

omit [DecidableEq J] in
/-- For the fibres of `g : X → J` as blocks, the exponent assembled from the restrictions of `η`
to the fibres is `η`. -/
lemma blockExponent_fiber (g : X → J) (η : X →₀ ℕ) :
    blockExponent (Y := fun j ↦ {x : X // g x = j})
      (fun j ↦ Function.Embedding.subtype fun x ↦ g x = j)
      (fun _ ↦ η.comapDomain Subtype.val Subtype.val_injective.injOn) = η := by
  ext x
  have h := blockExponent_apply (Y := fun j ↦ {x : X // g x = j})
    (fun j ↦ Function.Embedding.subtype fun x ↦ g x = j)
    (fun _ _ y y' h ↦ by
      have h' : (y : X) = y' := h
      rw [← y.2, ← y'.2, h'])
    (fun _ ↦ η.comapDomain Subtype.val Subtype.val_injective.injOn) (g x) ⟨x, rfl⟩
  simpa using h

end blocks

end New
