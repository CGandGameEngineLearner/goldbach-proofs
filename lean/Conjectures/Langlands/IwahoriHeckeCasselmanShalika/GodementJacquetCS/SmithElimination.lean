
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.LocalField


/-!
# Integral two-sided reduction by a maximal pivot

At each stage the unreduced rows and columns have a common index set.
Swap a maximal-norm entry to the diagonal and clear its row and column
by square-zero shears. The norm bound ensures both shears are in K.
-/

noncomputable section
open Finset Matrix
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open Whittaker

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {n : ℕ}

namespace Smith

/-- A shear expressed by a square-zero endomorphism. -/
def clear {A : Mat F n} (h : A * A = 0) : GroupOf n F where
  val := 1 - A
  inv := 1 + A
  val_inv := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, h]; simp
  inv_val := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, h]; simp

theorem clear_mem {A : Mat F n} (h : A * A = 0) (ha : ∀ i j, A i j ∈ integers F) :
    clear h ∈ compact (integers F) n := by
  have ho (i j : Fin n) : (1 : Mat F n) i j ∈ integers F := by
    rw [Matrix.one_apply]
    split <;> simp
  exact ⟨fun i j => (integers F).sub_mem (ho i j) (ha i j),
         fun i j => (integers F).add_mem (ho i j) (ha i j)⟩

/-- Only the pivot column can be nonzero. -/
def blade (p : Fin n) (c : Fin n → F) : Mat F n :=
  Matrix.of fun i j => if j = p then c i else 0

omit [IsUltrametricDist F] in
theorem blade_mul (p : Fin n) (c : Fin n → F) (A : Mat F n) (i j : Fin n) :
    (blade p c * A) i j = c i * A p j := by
  rw [Matrix.mul_apply, sum_eq_single_of_mem p (mem_univ _)]
  · simp [blade]
  intro k _ hk
  simp [blade, hk]

omit [IsUltrametricDist F] in
theorem mul_blade (p : Fin n) (c : Fin n → F) (A : Mat F n) (i j : Fin n) :
    (A * (blade p c)ᵀ) i j = c j * A i p := by
  rw [Matrix.mul_apply, sum_eq_single_of_mem p (mem_univ _)]
  · simp [blade, mul_comm]
  intro k _ hk
  simp [blade, hk]

omit [IsUltrametricDist F] in
theorem nil {p : Fin n} {c : Fin n → F} (hc : c p = 0) :
    blade p c * blade p c = 0 := by
  ext i j
  rw [blade_mul]
  simp [blade, hc]

omit [IsUltrametricDist F] in
theorem nilT {p : Fin n} {c : Fin n → F} (hc : c p = 0) :
    (blade p c)ᵀ * (blade p c)ᵀ = 0 := by
  rw [← Matrix.transpose_mul, nil hc, Matrix.transpose_zero]

theorem blade_integral (p : Fin n) {c : Fin n → F} (hc : ∀ i, c i ∈ integers F) :
    ∀ i j, blade p c i j ∈ integers F := by
  intro i j
  rw [blade, Matrix.of_apply]
  split
  · apply hc
  · exact (integers F).zero_mem

omit [IsUltrametricDist F] in
/-- A single formula for the entry after both eliminations. -/
theorem reduced_entry {p : Fin n} {c d : Fin n → F} (hc : c p = 0) (hd : d p = 0)
    (g : GroupOf n F) (i j : Fin n) :
    (clear (nil hc) * g * clear (nilT hd)).val i j =
      g.val i j - c i * g.val p j - d j * (g.val i p - c i * g.val p p) := by
  change (((1 - blade p c) * g.val) * (1 - (blade p d)ᵀ)) i j = _
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_blade, Matrix.sub_mul,
    Matrix.one_mul, Matrix.sub_apply, Matrix.sub_apply, blade_mul, blade_mul]

/-- Only the indicated block may still have off-diagonal entries. -/
def supported (T : Finset (Fin n)) (g : GroupOf n F) : Prop :=
  ∀ i j, i ≠ j → g.val i j ≠ 0 → i ∈ T ∧ j ∈ T

variable {T : Finset (Fin n)} {g : GroupOf n F}

omit [IsUltrametricDist F] in
theorem step_supported (hg : supported T g) {p : Fin n}
    (h : g.val p p ≠ 0) {c d : Fin n → F} (hc : c p = 0) (hd : d p = 0)
    (hcol : ∀ i, i ≠ p → c i = g.val i p / g.val p p)
    (hrow : ∀ j, j ≠ p → d j = g.val p j / g.val p p) :
    supported (T.erase p) (clear (nil hc) * g * clear (nilT hd)) := by
  intro i j hij he
  rw [reduced_entry hc hd] at he
  have hi : i ≠ p := by
    rintro rfl
    rw [hc, zero_mul, zero_mul, sub_zero, sub_zero, hrow j hij.symm, div_mul_cancel₀ _ h,
      sub_self] at he
    contradiction
  have hj : j ≠ p := by
    rintro rfl
    rw [hcol i hij, div_mul_cancel₀ _ h, sub_self, mul_zero, sub_self] at he
    contradiction
  have hzero : g.val i p - c i * g.val p p = 0 := by
    rw [hcol i hi, div_mul_cancel₀ _ h, sub_self]
  rw [hzero, mul_zero, sub_zero, hcol i hi] at he
  by_cases h₁ : g.val i j = 0
  · have hl : g.val i p ≠ 0 := by intro h₂; exact he (by simp [h₁, h₂])
    have hr : g.val p j ≠ 0 := by intro h₂; exact he (by simp [h₁, h₂])
    exact ⟨mem_erase.mpr ⟨hi,(hg _ _ hi hl).1⟩, mem_erase.mpr ⟨hj,(hg _ _ hj.symm hr).2⟩⟩
  · exact ⟨mem_erase.mpr ⟨hi,(hg _ _ hij h₁).1⟩, mem_erase.mpr ⟨hj,(hg _ _ hij h₁).2⟩⟩

theorem eliminate (hg : supported T g) {p : Fin n}
    (h : g.val p p ≠ 0) (hm : ∀ i ∈ T, ∀ j ∈ T, ‖g.val i j‖ ≤ ‖g.val p p‖) :
    ∃ a ∈ compact (integers F) n, ∃ b ∈ compact (integers F) n,
      supported (T.erase p) (a * g * b) := by
  let c (i : Fin n) := if i = p then 0 else g.val i p / g.val p p
  let d (j : Fin n) := if j = p then 0 else g.val p j / g.val p p
  have hc : c p = 0 := by simp [c]
  have hd : d p = 0 := by simp [d]
  have hdiv (i j : Fin n) (hij : i ≠ j) : g.val i j / g.val p p ∈ integers F := by
    by_cases ht : g.val i j = 0
    · simp [ht]
    obtain ⟨hi,hj⟩ := hg _ _ hij ht
    rw [mem_integers, norm_div]
    exact (div_le_one₀ (norm_pos_iff.mpr h)).mpr (hm _ hi _ hj)
  have hci (i : Fin n) : c i ∈ integers F := by
    by_cases hi : i = p
    · simp [hi, hc]
    · simpa [c, hi] using hdiv i p hi
  have hdi (j : Fin n) : d j ∈ integers F := by
    by_cases hj : j = p
    · simp [hj, hd]
    · simpa [d, hj] using hdiv p j (Ne.symm hj)
  refine ⟨_, clear_mem (nil hc) (blade_integral p hci), _,
    clear_mem (nilT hd) (fun i j => blade_integral p hdi j i), ?_⟩
  exact step_supported hg h hc hd (fun i hi => by simp [c, hi]) (fun j hj => by simp [d, hj])

omit [IsUltrametricDist F] in
theorem swap_entry (g : GroupOf n F) (p q i j : Fin n) :
    (g * perm F (Equiv.swap p q)).val i j = g.val i (Equiv.swap p q j) := by
  change ((g.val i) ᵥ* (Equiv.swap p q).permMatrix F) j = _
  rw [Matrix.vecMul_permMatrix]
  rfl

omit [IsUltrametricDist F] in
theorem swap_preserves {p q : Fin n} (hp : p ∈ T) (hq : q ∈ T) (k : Fin n) :
    Equiv.swap p q k ∈ T ↔ k ∈ T := by
  by_cases h : k = p
  · simp [h, hp, hq]
  by_cases h' : k = q
  · simp [h', hp, hq]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

omit [IsUltrametricDist F] in
theorem swap_supported (hg : supported T g) {p q : Fin n} (hp : p ∈ T) (hq : q ∈ T) :
    supported T (g * perm F (Equiv.swap p q)) := by
  intro i j hij he
  rw [swap_entry] at he
  by_cases h : i = Equiv.swap p q j
  · have hj : j ∈ T := by
      by_contra hj
      have h₁ : j ≠ p := fun h => hj (h.symm ▸ hp)
      have h₂ : j ≠ q := fun h => hj (h.symm ▸ hq)
      exact hij (h.trans (Equiv.swap_apply_of_ne_of_ne h₁ h₂))
    exact ⟨h.symm ▸ (swap_preserves hp hq j).mpr hj, hj⟩
  obtain ⟨hi,hj⟩ := hg _ _ h he
  exact ⟨hi, (swap_preserves hp hq j).mp hj⟩

/-- Pivot reduction, decreasing the number of unresolved indices. -/
theorem step (hg : supported T g) (h : ¬∀ i j, i ≠ j → g.val i j = 0) :
    ∃ p ∈ T, ∃ a ∈ compact (integers F) n, ∃ b ∈ compact (integers F) n,
      supported (T.erase p) (a * g * b) := by
  push Not at h
  obtain ⟨i,j,hij,hgij⟩ := h
  have hm : (i,j) ∈ T ×ˢ T := mem_product.mpr (hg _ _ hij hgij)
  obtain ⟨⟨p,q⟩,hpq,hmax⟩ :=
    exists_max_image (T ×ˢ T) (fun x => ‖g.val x.1 x.2‖) ⟨_,hm⟩
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have hn : (g * perm F (Equiv.swap p q)).val p p ≠ 0 := by
    rw [swap_entry, Equiv.swap_apply_left]
    exact norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr hgij) (hmax (i,j) hm))
  have H (a : Fin n) (ha : a ∈ T) (b : Fin n) (hb : b ∈ T) :
      ‖(g * perm F (Equiv.swap p q)).val a b‖ ≤ ‖(g * perm F (Equiv.swap p q)).val p p‖ := by
    rw [swap_entry, swap_entry, Equiv.swap_apply_left]
    exact hmax (a, Equiv.swap p q b) (mem_product.mpr ⟨ha, (swap_preserves hp hq b).mpr hb⟩)
  obtain ⟨a,ha,b,hb,hs⟩ := eliminate (swap_supported hg hp hq) hn H
  refine ⟨p,hp,a,ha,_,(compact (integers F) n).mul_mem (perm_mem (Equiv.swap p q)) hb,?_⟩
  simpa only [mul_assoc] using hs

/-- Integral row and column operations diagonalize any invertible matrix.
The original entries themselves need not be integral. -/
theorem diagonalize (g : GroupOf n F) :
    ∃ a ∈ compact (integers F) n, ∃ b ∈ compact (integers F) n,
      ∀ i j, i ≠ j → (a * g * b).val i j = 0 := by
  suffices aux : ∀ (T : Finset (Fin n)) (M : GroupOf n F), supported T M →
      ∃ a ∈ compact (integers F) n, ∃ b ∈ compact (integers F) n,
        ∀ i j, i ≠ j → (a * M * b).val i j = 0 from
    aux univ g (fun _ _ _ _ => ⟨mem_univ _,mem_univ _⟩)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro M hM
    by_cases h : ∀ i j, i ≠ j → M.val i j = 0
    · exact ⟨1, (compact _ _).one_mem, 1, (compact _ _).one_mem, by simpa using h⟩
    obtain ⟨p,hp,a,ha,b,hb,hred⟩ := step hM h
    obtain ⟨a',ha',b',hb',hd⟩ := ih _ (erase_ssubset hp) _ hred
    refine ⟨_,(compact _ _).mul_mem ha' ha, _,(compact _ _).mul_mem hb hb', ?_⟩
    simpa only [mul_assoc] using hd

end Smith
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
