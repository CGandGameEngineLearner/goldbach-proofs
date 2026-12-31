import Mathlib
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.SpinTrace

namespace Conjectures.EdgePublic.FerroThermalTraceUniformBound

open scoped Classical

/-- Quadratic form of the single-pair swap projection `edgeH x y`:
`⟨f, edgeH x y f⟩ = (1/4) ∑_η (f η - f (η ∘ swap x y))^2`. -/
lemma edgeH_quad_eq {l : ℕ} (x y : ferroX l) (f : (ferroX l → Bool) → ℝ) :
    dotProduct f ((edgeH x y).mulVec f) =
      (1 / 4 : ℝ) * ∑ η : ferroX l → Bool, (f η - f (η ∘ Equiv.swap x y)) ^ 2 := by
  have hperm : ∀ η : ferroX l → Bool,
      ((permMat (Equiv.swap x y)).mulVec f) η = f (η ∘ Equiv.swap x y) := by
    intro η
    simp only [Matrix.mulVec, dotProduct, permMat]
    rw [Finset.sum_eq_single (η ∘ Equiv.swap x y)]
    · have hcomp : (η ∘ Equiv.swap x y) ∘ Equiv.swap x y = η := by ext z; simp
      simp [hcomp]
    · intro ζ _ hne
      have hneq : η ≠ ζ ∘ Equiv.swap x y := by
        intro h; apply hne; ext z; rw [h]; simp
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsq : ∑ η : ferroX l → Bool, f (η ∘ Equiv.swap x y) ^ 2 = ∑ η : ferroX l → Bool, f η ^ 2 := by
    let φ : (ferroX l → Bool) ≃ (ferroX l → Bool) :=
      { toFun := fun η => η ∘ Equiv.swap x y
        invFun := fun η => η ∘ Equiv.swap x y
        left_inv := fun η => by ext z; simp
        right_inv := fun η => by ext z; simp }
    exact Fintype.sum_equiv φ _ _ (fun _ => rfl)
  have hquad : dotProduct f ((edgeH x y).mulVec f) =
      (1 / 2 : ℝ) * ∑ η : ferroX l → Bool, (f η ^ 2 - f η * f (η ∘ Equiv.swap x y)) := by
    unfold edgeH
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec]
    congr 1
    simp only [dotProduct, Pi.sub_apply, hperm]
    refine Finset.sum_congr rfl fun η _ => ?_; ring
  rw [hquad]
  have hexp : ∑ η : ferroX l → Bool, (f η - f (η ∘ Equiv.swap x y)) ^ 2 =
      (∑ η, f η ^ 2) + (∑ η, f (η ∘ Equiv.swap x y) ^ 2) - 2 * ∑ η, f η * f (η ∘ Equiv.swap x y) := by
    have : ∀ η, (f η - f (η ∘ Equiv.swap x y)) ^ 2 =
        f η ^ 2 + f (η ∘ Equiv.swap x y) ^ 2 - 2 * (f η * f (η ∘ Equiv.swap x y)) := fun _ => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hsq, Finset.sum_sub_distrib]
  ring

lemma edgeH_quad_nonneg {l : ℕ} (x y : ferroX l) (f : (ferroX l → Bool) → ℝ) :
    0 ≤ dotProduct f ((edgeH x y).mulVec f) := by
  rw [edgeH_quad_eq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma edgeH_quad_comm {l : ℕ} (x y : ferroX l) (f : (ferroX l → Bool) → ℝ) :
    dotProduct f ((edgeH x y).mulVec f) = dotProduct f ((edgeH y x).mulVec f) := by
  simp only [edgeH, Equiv.swap_comm]

lemma edgeH_quad_self {l : ℕ} (x : ferroX l) (f : (ferroX l → Bool) → ℝ) :
    dotProduct f ((edgeH x x).mulVec f) = 0 := by
  rw [edgeH_quad_eq]; simp

/-- Weighted 3-site comparison on spin-1/2 configurations:
for any `r, s > 0` and any `x, y, z : ferroX l`,
`(r * s / (r + s)) * ⟨f, h_{xz} f⟩ ≤ r * ⟨f, h_{xy} f⟩ + s * ⟨f, h_{yz} f⟩`. -/
lemma edgeH_triangle_weighted {l : ℕ} (x y z : ferroX l) (f : (ferroX l → Bool) → ℝ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (r * s / (r + s)) * dotProduct f ((edgeH x z).mulVec f) ≤
      r * dotProduct f ((edgeH x y).mulVec f) + s * dotProduct f ((edgeH y z).mulVec f) := by
  by_cases hxz : x = z
  · subst hxz; rw [edgeH_quad_self, mul_zero]
    exact add_nonneg (mul_nonneg hr.le (edgeH_quad_nonneg _ _ _)) (mul_nonneg hs.le (edgeH_quad_nonneg _ _ _))
  by_cases hxy : x = y
  · subst hxy; rw [edgeH_quad_self, mul_zero, zero_add]
    have hle : r * s / (r + s) ≤ s := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_right hle (edgeH_quad_nonneg _ _ _)
  by_cases hyz : y = z
  · subst hyz; rw [edgeH_quad_self, mul_zero, add_zero]
    have hle : r * s / (r + s) ≤ r := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_right hle (edgeH_quad_nonneg _ _ _)
  -- Now `x, y, z` are pairwise distinct!
  rw [edgeH_quad_eq x z, edgeH_quad_eq x y, edgeH_quad_eq y z]
  have hgoal :
      (r * s / (r + s)) * ∑ η : ferroX l → Bool, (f η - f (η ∘ Equiv.swap x z)) ^ 2 ≤
      r * ∑ η : ferroX l → Bool, (f η - f (η ∘ Equiv.swap x y)) ^ 2 +
      s * ∑ η : ferroX l → Bool, (f η - f (η ∘ Equiv.swap y z)) ^ 2 := by
    let S1 : Finset (ferroX l → Bool) := Finset.univ.filter fun η => η x ≠ η z ∧ η y = η x
    let S2 : Finset (ferroX l → Bool) := Finset.univ.filter fun η => η x ≠ η z ∧ η y = η z
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro η h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2
      exact h1.2.1 (h1.2.2.symm.trans h2.2.2)
    have hlhs : ∑ η : ferroX l → Bool, (f η - f (η ∘ Equiv.swap x z)) ^ 2 =
        (∑ η ∈ S1, (f η - f (η ∘ Equiv.swap x z)) ^ 2) +
        (∑ η ∈ S2, (f η - f (η ∘ Equiv.swap x z)) ^ 2) := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun η _ hnot => ?_
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hsame : η x = η z := by
        by_contra hne
        cases hx : η x <;> cases hy : η y <;> cases hz : η z <;> simp_all
      have heq : η ∘ Equiv.swap x z = η := by
        ext u
        by_cases h1 : u = x
        · subst h1; simp [hsame]
        · by_cases h2 : u = z
          · subst h2; simp [hsame]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [heq, sub_self, sq, mul_zero]
    -- Pointwise weighted Cauchy-Schwarz: `(rs/(r+s)) (a - c)^2 ≤ r (a - b)^2 + s (b - c)^2`
    have hcs : ∀ a b c : ℝ, (r * s / (r + s)) * (a - c) ^ 2 ≤ r * (a - b) ^ 2 + s * (b - c) ^ 2 := by
      intro a b c
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have hsq : 0 ≤ (r * (a - b) - s * (b - c)) ^ 2 := sq_nonneg _
      nlinarith [hsq]
    have hS1_eq : ∀ η ∈ S1, (η ∘ Equiv.swap y z) ∘ Equiv.swap x y = η ∘ Equiv.swap x z := by
      intro η hη
      simp only [S1, Finset.mem_filter] at hη
      ext u
      simp only [Function.comp, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hS2_eq : ∀ η ∈ S2, (η ∘ Equiv.swap x y) ∘ Equiv.swap y z = η ∘ Equiv.swap x z := by
      intro η hη
      simp only [S2, Finset.mem_filter] at hη
      ext u
      simp only [Function.comp, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have hS1_bd : (r * s / (r + s)) * ∑ η ∈ S1, (f η - f (η ∘ Equiv.swap x z)) ^ 2 ≤
        r * ∑ η ∈ S1, (f (η ∘ Equiv.swap y z) - f ((η ∘ Equiv.swap y z) ∘ Equiv.swap x y)) ^ 2 +
        s * ∑ η ∈ S1, (f η - f (η ∘ Equiv.swap y z)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun η hη => ?_
      rw [← hS1_eq η hη]
      have h := hcs (f ((η ∘ Equiv.swap y z) ∘ Equiv.swap x y)) (f (η ∘ Equiv.swap y z)) (f η)
      have e1 : (f ((η ∘ Equiv.swap y z) ∘ Equiv.swap x y) - f η) ^ 2 = (f η - f ((η ∘ Equiv.swap y z) ∘ Equiv.swap x y)) ^ 2 := by ring
      have e2 : (f ((η ∘ Equiv.swap y z) ∘ Equiv.swap x y) - f (η ∘ Equiv.swap y z)) ^ 2 = (f (η ∘ Equiv.swap y z) - f ((η ∘ Equiv.swap y z) ∘ Equiv.swap x y)) ^ 2 := by ring
      have e3 : (f (η ∘ Equiv.swap y z) - f η) ^ 2 = (f η - f (η ∘ Equiv.swap y z)) ^ 2 := by ring
      linarith
    have hS2_bd : (r * s / (r + s)) * ∑ η ∈ S2, (f η - f (η ∘ Equiv.swap x z)) ^ 2 ≤
        r * ∑ η ∈ S2, (f η - f (η ∘ Equiv.swap x y)) ^ 2 +
        s * ∑ η ∈ S2, (f (η ∘ Equiv.swap x y) - f ((η ∘ Equiv.swap x y) ∘ Equiv.swap y z)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun η hη => ?_
      rw [← hS2_eq η hη]
      exact hcs (f η) (f (η ∘ Equiv.swap x y)) (f ((η ∘ Equiv.swap x y) ∘ Equiv.swap y z))
    -- Re-index the two shifted sums: `η ↦ η ∘ swap y z` maps `S1` injectively into `S_xy \ S2`!
    let φyz : (ferroX l → Bool) ≃ (ferroX l → Bool) :=
      { toFun := fun η => η ∘ Equiv.swap y z
        invFun := fun η => η ∘ Equiv.swap y z
        left_inv := fun η => by ext u; simp
        right_inv := fun η => by ext u; simp }
    let φxy : (ferroX l → Bool) ≃ (ferroX l → Bool) :=
      { toFun := fun η => η ∘ Equiv.swap x y
        invFun := fun η => η ∘ Equiv.swap x y
        left_inv := fun η => by ext u; simp
        right_inv := fun η => by ext u; simp }
    have hdisj_xy : Disjoint (S1.image φyz) S2 := by
      rw [Finset.disjoint_left]
      intro θ h1 h2
      rw [Finset.mem_image] at h1
      rcases h1 with ⟨η, hη, rfl⟩
      simp only [S1, S2, Finset.mem_filter, φyz, Equiv.coe_fn_mk, Function.comp] at hη h2
      have hx : Equiv.swap y z x = x := Equiv.swap_apply_of_ne_of_ne hxy hxz
      rw [hx, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
      exact h2.2.1 (hη.2.2.symm)
    have hdisj_yz : Disjoint S1 (S2.image φxy) := by
      rw [Finset.disjoint_left]
      intro θ h1 h2
      rw [Finset.mem_image] at h2
      rcases h2 with ⟨η, hη, rfl⟩
      simp only [S1, S2, Finset.mem_filter, φxy, Equiv.coe_fn_mk, Function.comp] at h1 hη
      have hz : Equiv.swap x y z = z := Equiv.swap_apply_of_ne_of_ne (fun h => hxz h.symm) (fun h => hyz h.symm)
      rw [hz, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
      exact h1.2.1 hη.2.2
    have hxy_sum : (∑ η ∈ S1, (f (η ∘ Equiv.swap y z) - f ((η ∘ Equiv.swap y z) ∘ Equiv.swap x y)) ^ 2) +
        (∑ η ∈ S2, (f η - f (η ∘ Equiv.swap x y)) ^ 2) ≤
        ∑ η : ferroX l → Bool, (f η - f (η ∘ Equiv.swap x y)) ^ 2 := by
      have himg : ∑ η ∈ S1, (f (η ∘ Equiv.swap y z) - f ((η ∘ Equiv.swap y z) ∘ Equiv.swap x y)) ^ 2 =
          ∑ θ ∈ S1.image φyz, (f θ - f (θ ∘ Equiv.swap x y)) ^ 2 :=
        (Finset.sum_image (f := fun θ => (f θ - f (θ ∘ Equiv.swap x y)) ^ 2)
          (fun a _ b _ h => φyz.injective h)).symm
      rw [himg, ← Finset.sum_union hdisj_xy]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hyz_sum : (∑ η ∈ S1, (f η - f (η ∘ Equiv.swap y z)) ^ 2) +
        (∑ η ∈ S2, (f (η ∘ Equiv.swap x y) - f ((η ∘ Equiv.swap x y) ∘ Equiv.swap y z)) ^ 2) ≤
        ∑ η : ferroX l → Bool, (f η - f (η ∘ Equiv.swap y z)) ^ 2 := by
      have himg : ∑ η ∈ S2, (f (η ∘ Equiv.swap x y) - f ((η ∘ Equiv.swap x y) ∘ Equiv.swap y z)) ^ 2 =
          ∑ θ ∈ S2.image φxy, (f θ - f (θ ∘ Equiv.swap y z)) ^ 2 :=
        (Finset.sum_image (f := fun θ => (f θ - f (θ ∘ Equiv.swap y z)) ^ 2)
          (fun a _ b _ h => φxy.injective h)).symm
      rw [himg, ← Finset.sum_union hdisj_yz]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    rw [hlhs, mul_add]
    nlinarith [hS1_bd, hS2_bd, hxy_sum, hyz_sum, hr, hs]
  nlinarith [hgoal]

/-- Path comparison `(Sl7)`: along any sequence `p : Fin (m + 1) → ferroX l`,
`⟨f, h_{p 0, p m} f⟩ ≤ m * ∑ k : Fin m, ⟨f, h_{p k, p (k+1)} f⟩`. -/
lemma edgeH_path_le {l : ℕ} : ∀ (m : ℕ) (p : Fin (m + 1) → ferroX l) (f : (ferroX l → Bool) → ℝ),
    dotProduct f ((edgeH (p 0) (p (Fin.last m))).mulVec f) ≤
      (m : ℝ) * ∑ k : Fin m, dotProduct f ((edgeH (p k.castSucc) (p k.succ)).mulVec f)
  | 0, p, f => by
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, edgeH_quad_self]; simp
  | 1, p, f => by
    simp only [Nat.cast_one, one_mul, Fin.sum_univ_one]
    exact le_rfl
  | m + 2, p, f => by
    let p' : Fin (m + 2) → ferroX l := fun i => p i.castSucc
    have ih := edgeH_path_le (m + 1) p' f
    have htri := edgeH_triangle_weighted (p 0) (p (Fin.last (m + 1)).castSucc) (p (Fin.last (m + 2))) f
      (r := (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) (s := (1 : ℝ)) (by positivity) (by norm_num)
    have hcoeff : ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) * 1) / ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1) =
        1 / ((m + 2 : ℕ) : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp; ring
    rw [hcoeff] at htri
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have htri' : dotProduct f ((edgeH (p 0) (p (Fin.last (m + 2)))).mulVec f) ≤
        ((m + 2 : ℕ) : ℝ) * ((1 / ((m + 1 : ℕ) : ℝ)) * dotProduct f ((edgeH (p 0) (p (Fin.last (m + 1)).castSucc)).mulVec f) +
          dotProduct f ((edgeH (p (Fin.last (m + 1)).castSucc) (p (Fin.last (m + 2)))).mulVec f)) := by
      have h1 := mul_le_mul_of_nonneg_left htri hm2_pos.le
      rw [← mul_assoc, mul_one_div_cancel hm2_pos.ne', one_mul, one_mul] at h1
      exact h1
    have hsum_split :
        ∑ k : Fin (m + 2), dotProduct f ((edgeH (p k.castSucc) (p k.succ)).mulVec f) =
        (∑ k : Fin (m + 1), dotProduct f ((edgeH (p' k.castSucc) (p' k.succ)).mulVec f)) +
        dotProduct f ((edgeH (p (Fin.last (m + 1)).castSucc) (p (Fin.last (m + 2)))).mulVec f) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
    rw [hsum_split]
    have hih' : (1 / ((m + 1 : ℕ) : ℝ)) * dotProduct f ((edgeH (p 0) (p (Fin.last (m + 1)).castSucc)).mulVec f) ≤
        ∑ k : Fin (m + 1), dotProduct f ((edgeH (p' k.castSucc) (p' k.succ)).mulVec f) := by
      have h1 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))
      rwa [← mul_assoc, one_div_mul_cancel hm1_pos.ne', one_mul] at h1
    nlinarith [htri', hih', hm2_pos]

/-- Axis-aligned box `[a 0, b 0) × [a 1, b 1) × [a 2, b 2)` embedded into `ferroX l = Fin 3 → ZMod (l + 3)`
via `Nat.cast`, assuming `b i ≤ l + 3`. -/
def boxSet (l : ℕ) (a b : Fin 3 → ℕ) : Finset (ferroX l) :=
  Finset.univ.filter fun x => ∀ i : Fin 3, a i ≤ (x i).val ∧ (x i).val < b i

/-- Directed nearest-neighbor edges lying strictly inside `boxSet l a b`. -/
def boxEdges (l : ℕ) (a b : Fin 3 → ℕ) : Finset (ferroE l) :=
  Finset.univ.filter fun e =>
    e.1 ∈ boxSet l a b ∧ (e.1 e.2).val + 1 < b e.2

lemma boxEdges_subset_endpoints {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3)
    {e : ferroE l} (he : e ∈ boxEdges l a b) :
    e.1 ∈ boxSet l a b ∧ ferroTip e ∈ boxSet l a b := by
  simp only [boxEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨he.1, ?_⟩
  simp only [boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  intro i
  by_cases hi : i = e.2
  · rw [hi]
    simp only [ferroTip, ↓reduceIte]
    have hlt : (e.1 e.2).val + 1 < l + 3 := lt_of_lt_of_le he.2 (hb e.2)
    have hval : (e.1 e.2 + 1).val = (e.1 e.2).val + 1 := by
      have : NeZero (l + 3) := ⟨by omega⟩
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3),
        Nat.mod_eq_of_lt hlt]
    rw [hval]; exact ⟨by have := (he.1 e.2).1; omega, he.2⟩
  · simp only [ferroTip, hi, ↓reduceIte, add_zero]
    exact he.1 i

/-- Helper: build a 1D step path along coordinate `dir` from `x` to `Function.update x dir ((t : ZMod (l + 3)))`
inside `boxSet l a b`. -/
private lemma box_coord_segment {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3)
    (dir : Fin 3) (x : ferroX l) (hx : x ∈ boxSet l a b) (t : ℕ) (ht1 : a dir ≤ t) (ht2 : t < b dir)
    (f : (ferroX l → Bool) → ℝ) :
    let y : ferroX l := Function.update x dir (t : ZMod (l + 3))
    let m : ℕ := Int.natAbs ((t : ℤ) - ((x dir).val : ℤ))
    dotProduct f ((edgeH x y).mulVec f) ≤
      (m : ℝ) * ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = dir ∧ ∀ j, j ≠ dir → e.1 j = x j),
        dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
  intro y m
  have : NeZero (l + 3) := ⟨by omega⟩
  set s := (x dir).val
  have hs_lo : a dir ≤ s := (Finset.mem_filter.mp hx).2 dir |>.1
  have hs_hi : s < b dir := (Finset.mem_filter.mp hx).2 dir |>.2
  -- Define step path of length `m` from `min s t` to `max s t`
  let lo := min s t
  let hi := max s t
  have hm_eq : hi - lo = m := by dsimp only [lo, hi, m]; omega
  let p : Fin (m + 1) → ferroX l := fun k => Function.update x dir ((lo + k.val : ℕ) : ZMod (l + 3))
  have hp0 : p 0 = Function.update x dir ((lo : ℕ) : ZMod (l + 3)) := by ext i; simp [p]
  have hpm : p (Fin.last m) = Function.update x dir ((hi : ℕ) : ZMod (l + 3)) := by
    ext i; simp only [p, Fin.val_last, show lo + m = hi by omega]
  have hx_eq : x = Function.update x dir ((s : ℕ) : ZMod (l + 3)) := by
    ext i; by_cases h : i = dir
    · subst h; simp [s]
    · simp [h]
  have hpair : dotProduct f ((edgeH x y).mulVec f) = dotProduct f ((edgeH (p 0) (p (Fin.last m))).mulVec f) := by
    rw [hp0, hpm]
    by_cases hst : s ≤ t
    · have hlo : lo = s := min_eq_left hst
      have hhi : hi = t := max_eq_right hst
      rw [hlo, hhi, ← hx_eq]
    · have hlo : lo = t := min_eq_right (le_of_not_ge hst)
      have hhi : hi = s := max_eq_left (le_of_not_ge hst)
      rw [hlo, hhi, ← hx_eq, edgeH_quad_comm]
  rw [hpair]
  refine (edgeH_path_le m p f).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
  let S_edges := (boxEdges l a b).filter (fun e => e.2 = dir ∧ ∀ j, j ≠ dir → e.1 j = x j)
  have hstep_edge : ∀ k : Fin m, (p k.castSucc, dir) ∈ S_edges ∧ ferroTip (p k.castSucc, dir) = p k.succ := by
    intro k
    have hk_lt : lo + k.val + 1 < b dir := by omega
    have hk_val : ((lo + k.val : ℕ) : ZMod (l + 3)).val = lo + k.val :=
      ZMod.val_natCast_of_lt (by have := hb dir; omega)
    constructor
    · simp only [S_edges, boxEdges, boxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i; by_cases hi' : i = dir
        · subst hi'; simp only [p, Function.update_self, Fin.val_castSucc, hk_val]; omega
        · simp only [p, Function.update_of_ne hi']; exact (Finset.mem_filter.mp hx).2 i
      · simp only [p, Function.update_self, Fin.val_castSucc, hk_val]; omega
      · intro j hj; simp [p, Function.update_of_ne hj]
    · ext i; by_cases hi' : i = dir
      · subst hi'; simp only [ferroTip, p, ↓reduceIte, Function.update_self, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
      · simp only [ferroTip, p, hi', ↓reduceIte, add_zero, Function.update_of_ne hi']
  have hsum_eq : ∑ k : Fin m, dotProduct f ((edgeH (p k.castSucc) (p k.succ)).mulVec f) =
      ∑ e ∈ Finset.univ.image (fun k : Fin m => (p k.castSucc, dir)),
        dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hstep_edge k).2]
    · intro k₁ _ k₂ _ heq
      have h1 : p k₁.castSucc dir = p k₂.castSucc dir := congr_fun (congr_arg Prod.fst heq) dir
      simp only [p, Function.update_self, Fin.val_castSucc] at h1
      have h2 := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by have := hb dir; omega), ZMod.val_natCast_of_lt (by have := hb dir; omega)] at h2
      exact Fin.ext (by omega)
  rw [hsum_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => edgeH_quad_nonneg _ _ _)
  intro e he
  rw [Finset.mem_image] at he
  rcases he with ⟨k, _, rfl⟩
  exact (hstep_edge k).1

/-- Box Casimir upper bound `(Ht2)`: for any axis-aligned box `B = boxSet l a b` with
`∀ i, b i - a i ≤ L` (`b i ≤ l + 3`),
`(1 / 2) * ∑ x ∈ B, ∑ y ∈ B, ⟨f, h_{xy} f⟩ ≤ 6 * L^2 * B.card * ∑ e ∈ boxEdges l a b, ⟨f, h_e f⟩`. -/
theorem box_casimir_le {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3) {L : ℝ} (hL : 0 ≤ L)
    (hside : ∀ i : Fin 3, ((b i - a i : ℕ) : ℝ) ≤ L) (f : (ferroX l → Bool) → ℝ) :
    (1 / 2 : ℝ) * ∑ x ∈ boxSet l a b, ∑ y ∈ boxSet l a b, dotProduct f ((edgeH x y).mulVec f) ≤
      6 * L ^ 2 * ((boxSet l a b).card : ℝ) *
        ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
  have : NeZero (l + 3) := ⟨by omega⟩
  set B := boxSet l a b
  -- For any `x, y ∈ B`, route `x → z1 → z2 → y` modifying coordinates `0`, then `1`, then `2`!
  have hxy_bound : ∀ x ∈ B, ∀ y ∈ B,
      dotProduct f ((edgeH x y).mulVec f) ≤
        3 * L * (
          (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2),
            dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
          (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2),
            dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
          (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1),
            dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f))) := by
    intro x hx y hy
    let z1 : ferroX l := Function.update x 0 (y 0)
    let z2 : ferroX l := Function.update z1 1 (y 1)
    have hz1_mem : z1 ∈ B := by
      simp only [B, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
      intro i; fin_cases i
      · simp [z1]; exact hy 0
      · simp [z1]; exact hx 1
      · simp [z1]; exact hx 2
    have hz2_mem : z2 ∈ B := by
      simp only [B, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
      intro i; fin_cases i
      · simp [z2, z1]; exact hy 0
      · simp [z2]; exact hy 1
      · simp [z2, z1]; exact hx 2
    have hz2_y : Function.update z2 2 (y 2) = y := by
      ext i; fin_cases i <;> simp [z2, z1]
    -- Apply 3-step path comparison to `[x, z1, z2, y]`
    let q : Fin 4 → ferroX l := ![x, z1, z2, y]
    have hpath3 := edgeH_path_le 3 q f
    have hq0 : q 0 = x := rfl
    have hq3 : q (Fin.last 3) = y := rfl
    rw [hq0, hq3, Fin.sum_univ_three] at hpath3
    have hstep0 : dotProduct f ((edgeH x z1).mulVec f) ≤
        L * ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
      have h := box_coord_segment hb 0 x hx (y 0).val ((Finset.mem_filter.mp hy).2 0).1 ((Finset.mem_filter.mp hy).2 0).2 f
      simp only [ZMod.natCast_zmod_val] at h
      have hfilt : (boxEdges l a b).filter (fun e => e.2 = 0 ∧ ∀ j : Fin 3, j ≠ 0 → e.1 j = x j) =
          (boxEdges l a b).filter (fun e => e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2) := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 1 (by decide), h3 2 (by decide)⟩,
          fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun j hj => by fin_cases j <;> simp_all⟩⟩
      rw [hfilt] at h
      have hm_le : ((Int.natAbs (((y 0).val : ℤ) - ((x 0).val : ℤ)) : ℕ) : ℝ) ≤ L := by
        have hx0 := (Finset.mem_filter.mp hx).2 0
        have hy0 := (Finset.mem_filter.mp hy).2 0
        have hnat : Int.natAbs (((y 0).val : ℤ) - ((x 0).val : ℤ)) ≤ b 0 - a 0 := by omega
        exact (Nat.cast_le.mpr hnat).trans (hside 0)
      exact h.trans (mul_le_mul_of_nonneg_right hm_le (Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _))
    have hstep1 : dotProduct f ((edgeH z1 z2).mulVec f) ≤
        L * ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
      have h := box_coord_segment hb 1 z1 hz1_mem (y 1).val ((Finset.mem_filter.mp hy).2 1).1 ((Finset.mem_filter.mp hy).2 1).2 f
      simp only [ZMod.natCast_zmod_val] at h
      have hfilt : (boxEdges l a b).filter (fun e => e.2 = 1 ∧ ∀ j : Fin 3, j ≠ 1 → e.1 j = z1 j) =
          (boxEdges l a b).filter (fun e => e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2) := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by simpa [z1] using h3 0 (by decide), by simpa [z1] using h3 2 (by decide)⟩,
          fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun j hj => by fin_cases j <;> simp_all [z1]⟩⟩
      rw [hfilt] at h
      have hm_le : ((Int.natAbs (((y 1).val : ℤ) - ((z1 1).val : ℤ)) : ℕ) : ℝ) ≤ L := by
        have hx1 := (Finset.mem_filter.mp hz1_mem).2 1
        have hy1 := (Finset.mem_filter.mp hy).2 1
        have hnat : Int.natAbs (((y 1).val : ℤ) - ((z1 1).val : ℤ)) ≤ b 1 - a 1 := by omega
        exact (Nat.cast_le.mpr hnat).trans (hside 1)
      exact h.trans (mul_le_mul_of_nonneg_right hm_le (Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _))
    have hstep2 : dotProduct f ((edgeH z2 y).mulVec f) ≤
        L * ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
      have h := box_coord_segment hb 2 z2 hz2_mem (y 2).val ((Finset.mem_filter.mp hy).2 2).1 ((Finset.mem_filter.mp hy).2 2).2 f
      simp only [ZMod.natCast_zmod_val, hz2_y] at h
      have hfilt : (boxEdges l a b).filter (fun e => e.2 = 2 ∧ ∀ j : Fin 3, j ≠ 2 → e.1 j = z2 j) =
          (boxEdges l a b).filter (fun e => e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1) := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by simpa [z2, z1] using h3 0 (by decide), by simpa [z2] using h3 1 (by decide)⟩,
          fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun j hj => by fin_cases j <;> simp_all [z2, z1]⟩⟩
      rw [hfilt] at h
      have hm_le : ((Int.natAbs (((y 2).val : ℤ) - ((z2 2).val : ℤ)) : ℕ) : ℝ) ≤ L := by
        have hx2 := (Finset.mem_filter.mp hz2_mem).2 2
        have hy2 := (Finset.mem_filter.mp hy).2 2
        have hnat : Int.natAbs (((y 2).val : ℤ) - ((z2 2).val : ℤ)) ≤ b 2 - a 2 := by omega
        exact (Nat.cast_le.mpr hnat).trans (hside 2)
      exact h.trans (mul_le_mul_of_nonneg_right hm_le (Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _))
    change dotProduct f ((edgeH x y).mulVec f) ≤ _
    have hq_terms :
        dotProduct f ((edgeH (q 0) (q 1)).mulVec f) +
        dotProduct f ((edgeH (q 1) (q 2)).mulVec f) +
        dotProduct f ((edgeH (q 2) (q 3)).mulVec f) =
        dotProduct f ((edgeH x z1).mulVec f) +
        dotProduct f ((edgeH z1 z2).mulVec f) +
        dotProduct f ((edgeH z2 y).mulVec f) := rfl
    push_cast at hpath3
    linarith [hpath3, hq_terms, hstep0, hstep1, hstep2]
  -- Count how many `(x, y) ∈ B × B` use a given edge `e ∈ boxEdges l a b`!
  have hfiber_card : ∀ (dir : Fin 3) (c : Fin 3 → ZMod (l + 3)),
      ((B.filter fun x => ∀ j, j ≠ dir → x j = c j).card : ℝ) ≤ L := by
    intro dir c
    have hle : (B.filter fun x => ∀ j, j ≠ dir → x j = c j).card ≤ b dir - a dir := by
      have hinj : (B.filter fun x => ∀ j, j ≠ dir → x j = c j).card ≤ (Finset.Ico (a dir) (b dir)).card := by
        refine Finset.card_le_card_of_injOn (fun x => (x dir).val) ?_ ?_
        · intro x hx
          simp only [B, boxSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
          exact hx.1.2 dir
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
          ext j; by_cases hj : j = dir
          · subst hj; exact ZMod.val_injective (l + 3) heq
          · rw [hx₁.2 j hj, hx₂.2 j hj]
      simpa [Nat.card_Ico] using hinj
    exact (Nat.cast_le.mpr hle).trans (hside dir)
  -- Sum `hxy_bound` over `x ∈ B, y ∈ B` and swap summation with `e ∈ boxEdges l a b`
  have hsum_all : ∑ x ∈ B, ∑ y ∈ B, dotProduct f ((edgeH x y).mulVec f) ≤
      3 * L * ((4 * L * (B.card : ℝ)) * ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) := by
    have h1 : ∑ x ∈ B, ∑ y ∈ B, dotProduct f ((edgeH x y).mulVec f) ≤
        3 * L * (
          (∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2),
            dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
          (∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2),
            dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
          (∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1),
            dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f))) := by
      have hsum := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hxy_bound x hx y hy
      simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
      exact hsum
    -- Bound each of the 3 directional sums by `L * B.card * ∑_{e, e.2 = dir} ⟨f, h_e f⟩`!
    have hdir0 : ∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) ≤
        L * (B.card : ℝ) * ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 0),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      have hswap : ∑ y ∈ B, ∑ x ∈ B, ∑ e ∈ boxEdges l a b,
            (if e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) =
          ∑ e ∈ boxEdges l a b, if e.2 = 0 then
            ((B.card : ℝ) * ((B.filter fun x => e.1 1 = x 1 ∧ e.1 2 = x 2).card : ℝ)) *
              dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0 := by
        calc ∑ y ∈ B, ∑ x ∈ B, ∑ e ∈ boxEdges l a b,
              (if e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0)
            = ∑ y ∈ B, ∑ e ∈ boxEdges l a b, ∑ x ∈ B,
              (if e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ e ∈ boxEdges l a b, ∑ _y ∈ B, ∑ x ∈ B,
              (if e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases he0 : e.2 = 0
              · simp only [he0, true_and, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_assoc]
              · simp [he0]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      split_ifs with he0
      · have hfc : ((B.filter fun x => e.1 1 = x 1 ∧ e.1 2 = x 2).card : ℝ) ≤ L := by
          have hfeq : B.filter (fun x => e.1 1 = x 1 ∧ e.1 2 = x 2) =
              B.filter (fun x => ∀ j : Fin 3, j ≠ 0 → x j = e.1 j) := by
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hx, h1, h2⟩ => ⟨hx, fun j hj => by fin_cases j <;> simp_all⟩,
              fun ⟨hx, h⟩ => ⟨hx, (h 1 (by decide)).symm, (h 2 (by decide)).symm⟩⟩
          rw [hfeq]; exact hfiber_card 0 e.1
        have hmul : (B.card : ℝ) * ((B.filter fun x => e.1 1 = x 1 ∧ e.1 2 = x 2).card : ℝ) ≤ L * (B.card : ℝ) := by
          nlinarith [hfc, Nat.cast_nonneg (α := ℝ) B.card]
        exact mul_le_mul_of_nonneg_right hmul (edgeH_quad_nonneg _ _ _)
      · simp
    have hdir2 : ∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) ≤
        L * (B.card : ℝ) * ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 2),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
      simp only [Finset.sum_filter]
      have hswap : ∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ boxEdges l a b,
            (if e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) =
          ∑ e ∈ boxEdges l a b, if e.2 = 2 then
            ((B.card : ℝ) * ((B.filter fun y => e.1 0 = y 0 ∧ e.1 1 = y 1).card : ℝ)) *
              dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0 := by
        calc ∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ boxEdges l a b,
              (if e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0)
            = ∑ x ∈ B, ∑ e ∈ boxEdges l a b, ∑ y ∈ B,
              (if e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ e ∈ boxEdges l a b, ∑ _x ∈ B, ∑ y ∈ B,
              (if e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases he2 : e.2 = 2
              · simp only [he2, true_and, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_assoc]
              · simp [he2]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      split_ifs with he2
      · have hfc : ((B.filter fun y => e.1 0 = y 0 ∧ e.1 1 = y 1).card : ℝ) ≤ L := by
          have hfeq : B.filter (fun y => e.1 0 = y 0 ∧ e.1 1 = y 1) =
              B.filter (fun y => ∀ j : Fin 3, j ≠ 2 → y j = e.1 j) := by
            ext y; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hy, h1, h2⟩ => ⟨hy, fun j hj => by fin_cases j <;> simp_all⟩,
              fun ⟨hy, h⟩ => ⟨hy, (h 0 (by decide)).symm, (h 1 (by decide)).symm⟩⟩
          rw [hfeq]; exact hfiber_card 2 e.1
        have hmul : (B.card : ℝ) * ((B.filter fun y => e.1 0 = y 0 ∧ e.1 1 = y 1).card : ℝ) ≤ L * (B.card : ℝ) := by
          nlinarith [hfc, Nat.cast_nonneg (α := ℝ) B.card]
        exact mul_le_mul_of_nonneg_right hmul (edgeH_quad_nonneg _ _ _)
      · simp
    have hdir1 : ∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) ≤
        L * (B.card : ℝ) * ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 1),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
      simp only [Finset.sum_filter]
      have hswap : ∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ boxEdges l a b,
            (if e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) =
          ∑ e ∈ boxEdges l a b, if e.2 = 1 then
            (((B.filter fun x => e.1 2 = x 2).card : ℝ) * ((B.filter fun y => e.1 0 = y 0).card : ℝ)) *
              dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0 := by
        calc ∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ boxEdges l a b,
              (if e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0)
            = ∑ x ∈ B, ∑ e ∈ boxEdges l a b, ∑ y ∈ B,
              (if e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ e ∈ boxEdges l a b, ∑ x ∈ B, ∑ y ∈ B,
              (if e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases he1 : e.2 = 1
              · simp only [he1, true_and, ↓reduceIte]
                have hinner : ∀ x ∈ B, ∑ y ∈ B, (if e.1 0 = y 0 ∧ e.1 2 = x 2 then dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0) =
                    if e.1 2 = x 2 then ((B.filter fun y => e.1 0 = y 0).card : ℝ) * dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) else 0 := by
                  intro x _
                  by_cases hx2 : e.1 2 = x 2
                  · simp [hx2, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
                  · simp [hx2]
                rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_assoc]
              · simp [he1]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      split_ifs with he1
      · -- Cardinality bound: `|B_x2| * |B_y0| = (s0 * s1) * (s1 * s2) = s1 * (s0 * s1 * s2) = s1 * B.card ≤ L * B.card`!
        have hBcard : B.card = (b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2) := by
          have hbij : B.card = (Finset.Ico (a 0) (b 0) ×ˢ Finset.Ico (a 1) (b 1) ×ˢ Finset.Ico (a 2) (b 2)).card := by
            symm
            refine Finset.card_bij (fun p _ => fun i : Fin 3 => match i with
                | 0 => (p.1 : ZMod (l + 3))
                | 1 => (p.2.1 : ZMod (l + 3))
                | 2 => (p.2.2 : ZMod (l + 3))) ?_ ?_ ?_
            · rintro ⟨u0, u1, u2⟩ hp
              simp only [Finset.mem_product, Finset.mem_Ico] at hp
              simp only [B, boxSet, Finset.mem_filter, Finset.mem_univ, true_and]
              intro i; fin_cases i
              · dsimp only; rw [ZMod.val_natCast_of_lt (by have := hb 0; omega)]; exact hp.1
              · dsimp only; rw [ZMod.val_natCast_of_lt (by have := hb 1; omega)]; exact hp.2.1
              · dsimp only; rw [ZMod.val_natCast_of_lt (by have := hb 2; omega)]; exact hp.2.2
            · rintro ⟨u0, u1, u2⟩ hp1 ⟨v0, v1, v2⟩ hp2 heq
              simp only [Finset.mem_product, Finset.mem_Ico] at hp1 hp2
              have h0 := congr_arg ZMod.val (congr_fun heq 0)
              have h1 := congr_arg ZMod.val (congr_fun heq 1)
              have h2 := congr_arg ZMod.val (congr_fun heq 2)
              dsimp only at h0 h1 h2
              rw [ZMod.val_natCast_of_lt (by have := hb 0; omega), ZMod.val_natCast_of_lt (by have := hb 0; omega)] at h0
              rw [ZMod.val_natCast_of_lt (by have := hb 1; omega), ZMod.val_natCast_of_lt (by have := hb 1; omega)] at h1
              rw [ZMod.val_natCast_of_lt (by have := hb 2; omega), ZMod.val_natCast_of_lt (by have := hb 2; omega)] at h2
              exact Prod.ext h0 (Prod.ext h1 h2)
            · intro x hx
              simp only [B, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              refine ⟨((x 0).val, (x 1).val, (x 2).val), ?_, ?_⟩
              · simp only [Finset.mem_product, Finset.mem_Ico]; exact ⟨hx 0, hx 1, hx 2⟩
              · ext i; fin_cases i <;> simp
          rw [hbij, Finset.card_product, Finset.card_product, Nat.card_Ico, Nat.card_Ico, Nat.card_Ico, mul_assoc]
        have hfx2 : (B.filter fun x => e.1 2 = x 2).card ≤ (b 0 - a 0) * (b 1 - a 1) := by
          have hinj : (B.filter fun x => e.1 2 = x 2).card ≤ (Finset.Ico (a 0) (b 0) ×ˢ Finset.Ico (a 1) (b 1)).card := by
            refine Finset.card_le_card_of_injOn (fun x => ((x 0).val, (x 1).val)) ?_ ?_
            · intro x hx
              simp only [B, boxSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx ⊢
              exact ⟨hx.1.2 0, hx.1.2 1⟩
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
              ext i; fin_cases i
              · exact ZMod.val_injective (l + 3) (congr_arg Prod.fst heq)
              · exact ZMod.val_injective (l + 3) (congr_arg Prod.snd heq)
              · dsimp only; exact hx₁.2.symm.trans hx₂.2
          simpa [Finset.card_product, Nat.card_Ico] using hinj
        have hfy0 : (B.filter fun y => e.1 0 = y 0).card ≤ (b 1 - a 1) * (b 2 - a 2) := by
          have hinj : (B.filter fun y => e.1 0 = y 0).card ≤ (Finset.Ico (a 1) (b 1) ×ˢ Finset.Ico (a 2) (b 2)).card := by
            refine Finset.card_le_card_of_injOn (fun y => ((y 1).val, (y 2).val)) ?_ ?_
            · intro y hy
              simp only [B, boxSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hy ⊢
              exact ⟨hy.1.2 1, hy.1.2 2⟩
            · intro y₁ hy₁ y₂ hy₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
              ext i; fin_cases i
              · dsimp only; exact hy₁.2.symm.trans hy₂.2
              · exact ZMod.val_injective (l + 3) (congr_arg Prod.fst heq)
              · exact ZMod.val_injective (l + 3) (congr_arg Prod.snd heq)
          simpa [Finset.card_product, Nat.card_Ico] using hinj
        have hprod_le : (((B.filter fun x => e.1 2 = x 2).card : ℝ) * ((B.filter fun y => e.1 0 = y 0).card : ℝ)) ≤ L * (B.card : ℝ) := by
          have h1 : (((B.filter fun x => e.1 2 = x 2).card * (B.filter fun y => e.1 0 = y 0).card : ℕ) : ℝ) ≤
              (((b 1 - a 1) * B.card : ℕ) : ℝ) := by
            refine Nat.cast_le.mpr ?_
            rw [hBcard]
            calc (B.filter fun x => e.1 2 = x 2).card * (B.filter fun y => e.1 0 = y 0).card
                ≤ ((b 0 - a 0) * (b 1 - a 1)) * ((b 1 - a 1) * (b 2 - a 2)) := Nat.mul_le_mul hfx2 hfy0
              _ = (b 1 - a 1) * ((b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2)) := by ring
          push_cast at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (hside 1) (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_right hprod_le (edgeH_quad_nonneg _ _ _)
      · simp
    -- Combine the 3 disjoint direction subsets of `boxEdges l a b`!
    have hsplit_dir :
        (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 0), dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
        (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 1), dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
        (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 2), dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) =
        ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases e with ⟨u, dir⟩; fin_cases dir <;> simp
    have hle_sum :
        (∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 0 ∧ e.1 1 = x 1 ∧ e.1 2 = x 2),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
        (∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 1 ∧ e.1 0 = y 0 ∧ e.1 2 = x 2),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
        (∑ x ∈ B, ∑ y ∈ B, ∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 2 ∧ e.1 0 = y 0 ∧ e.1 1 = y 1),
          dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) ≤
        4 * L * (B.card : ℝ) * ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
      have hcomb : L * (B.card : ℝ) * ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) ≤
          4 * L * (B.card : ℝ) * ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
        have hnn : 0 ≤ L * (B.card : ℝ) * ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) :=
          mul_nonneg (mul_nonneg hL (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _)
        linarith
      have hsplit' : L * (B.card : ℝ) * (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 0), dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
          L * (B.card : ℝ) * (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 1), dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) +
          L * (B.card : ℝ) * (∑ e ∈ (boxEdges l a b).filter (fun e => e.2 = 2), dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f)) =
          L * (B.card : ℝ) * ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by
        rw [← mul_add, ← mul_add, hsplit_dir]
      linarith [hdir0, hdir1, hdir2, hsplit', hcomb]
    exact h1.trans (mul_le_mul_of_nonneg_left hle_sum (by positivity))
  have heq : (1 / 2 : ℝ) * (3 * L * (4 * L * (B.card : ℝ) * ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f))) =
      6 * L ^ 2 * (B.card : ℝ) * ∑ e ∈ boxEdges l a b, dotProduct f ((edgeH e.1 (ferroTip e)).mulVec f) := by ring
  linarith [hsum_all, heq]

end Conjectures.EdgePublic.FerroThermalTraceUniformBound
