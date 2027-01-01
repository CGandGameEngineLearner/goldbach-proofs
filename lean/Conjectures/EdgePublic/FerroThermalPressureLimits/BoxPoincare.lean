import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.NeumannCoarse
import Conjectures.EdgePublic.FerroThermalPressureLimits.BoxCollision

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators

/-! ### Part 6b: Boundary-Strip Mass Bound & `p`-Particle Cube Poincaré Inequality -/

/-- Boundary-strip predicate: `x` is injective, NOT in `BadConf r₁`, and some particle lies within
distance `s` of the upper face `L i` (since coarse cubes `[c i * s, (c i + 1) * s)` cover `[0, G i * s)`). -/
def BdyConf {L : Fin 3 → ℕ} {p : ℕ} (G : Fin 3 → ℕ) (s r₁ : ℕ) (x : Fin p → Box3 L) : Prop :=
  Function.Injective x ∧ ¬ BadConf r₁ x ∧ ∃ k : Fin p, ∃ i : Fin 3, G i * s ≤ (x k i).val

/-- Boundary-strip mass bound: for `x ∈ BdyConf G s r₁` with `G i * s + s ≥ L i` and `r₁ + s ≤ L i`,
shifting `x k` inward along axis `i` by `t ∈ {1..r₁}` is collision-free (since `¬ BadConf r₁ x`)! -/
theorem boundary_strip_mass_le {L : Fin 3 → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (G : Fin 3 → ℕ) (s r₁ : ℕ) (_hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hstrip : ∀ i : Fin 3, L i ≤ G i * s + s)
    (hinward : ∀ i : Fin 3, r₁ + s ≤ L i)
    (f : (Fin p → Box3 L) → ℝ) :
    (∑ x : Fin p → Box3 L, if BdyConf G s r₁ x then f x ^ 2 else 0) ≤
      6 * (p : ℝ) * ((s : ℝ) / (r₁ : ℝ)) *
        (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
      6 * (p : ℝ) * ((s : ℝ) * (r₁ : ℝ)) * rawEnergyP f := by
  have hr_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁
  let WitB (k : Fin p) (i : Fin 3) (x : Fin p → Box3 L) : Prop :=
    Function.Injective x ∧ ¬ BadConf r₁ x ∧ G i * s ≤ (x k i).val
  have hsingle : ∀ (k : Fin p) (i : Fin 3),
      (∑ x : Fin p → Box3 L, if WitB k i x then f x ^ 2 else 0) ≤
        2 * ((s : ℝ) / (r₁ : ℝ)) *
          (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
        2 * ((s : ℝ) * (r₁ : ℝ)) * ∑ w : Fin p → Box3 L, edgeDiffSq f w k i := by
    intro k i
    let W := Finset.univ.filter (WitB k i)
    let shiftSet : Finset ℕ := Finset.Icc 1 r₁
    have hshift_card : shiftSet.card = r₁ := by rw [Nat.card_Icc]; omega
    have hpt : ∀ x ∈ W, f x ^ 2 ≤ (r₁ : ℝ)⁻¹ * ∑ m ∈ shiftSet,
        (2 * f (Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))) ^ 2 +
         2 * (r₁ : ℝ) * ∑ t : Fin (L i),
            if (x k i).val - m ≤ t.val ∧ t.val < (x k i).val
            then edgeDiffSq f (Function.update x k (Function.update (x k) i t)) k i else 0) := by
      intro x hx
      have hW := (Finset.mem_filter.mp hx).2
      have hxi_ge : r₁ ≤ (x k i).val := by have := hstrip i; have := hinward i; have := hW.2.2; omega
      have hterm : ∀ m ∈ shiftSet, f x ^ 2 ≤
          2 * f (Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))) ^ 2 +
          2 * (r₁ : ℝ) * ∑ t : Fin (L i),
            if (x k i).val - m ≤ t.val ∧ t.val < (x k i).val
            then edgeDiffSq f (Function.update x k (Function.update (x k) i t)) k i else 0 := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        have hfree : ∀ t (ht : t < L i), min ((x k i).val) ((x k i).val - m) ≤ t → t ≤ max ((x k i).val) ((x k i).val - m) →
            ∀ j, j ≠ k → x j ≠ setCoord (x k) i t ht := fun t ht h1 h2 j hj heq => by
          apply hW.2.1; refine ⟨hW.1, k, j, hj.symm, ?_⟩
          refine (distInf_le_iff (x k) (x j) (2 * r₁)).mpr fun a => ?_
          rw [heq]; by_cases ha : a = i
          · subst ha; simp only [setCoord_self]; unfold natDist; omega
          · simp [setCoord, ha, natDist_self]
        have hline := line_diff_sq_le_sum f x k i (fun _ _ _ _ h => hW.1 h) (x k)
          (x k i).isLt (by have := (x k i).isLt; omega : (x k i).val - m < L i) hfree
        rw [setCoord_same_val (x k) i (x k i).isLt, Function.update_eq_self] at hline
        have hmin : min (x k i).val ((x k i).val - m) = (x k i).val - m := min_eq_right (by omega)
        have hmax : max (x k i).val ((x k i).val - m) = (x k i).val := max_eq_left (by omega)
        have hnd : (natDist (x k i).val ((x k i).val - m) : ℝ) ≤ (r₁ : ℝ) := by
          exact_mod_cast (by unfold natDist; omega : natDist (x k i).val ((x k i).val - m) ≤ r₁)
        rw [hmin, hmax] at hline
        have hS_nn : 0 ≤ ∑ t : Fin (L i), if (x k i).val - m ≤ t.val ∧ t.val < (x k i).val
            then edgeDiffSq f (Function.update x k (Function.update (x k) i t)) k i else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]
        have hsq : f x ^ 2 ≤ 2 * f (Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))) ^ 2 +
            2 * (f (Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))) - f x) ^ 2 := by
          nlinarith [sq_nonneg (f (Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))) +
            (f (Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))) - f x))]
        linarith [hline.trans (mul_le_mul_of_nonneg_right hnd hS_nn)]
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, hshift_card, nsmul_eq_mul] at hsum
      calc f x ^ 2 = (r₁ : ℝ)⁻¹ * ((r₁ : ℝ) * f x ^ 2) := by field_simp [hr_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hsum_sp : ∑ x : Fin p → Box3 L, (if WitB k i x then f x ^ 2 else 0) ≤
        (r₁ : ℝ)⁻¹ * (2 * ∑ x ∈ W, ∑ m ∈ shiftSet,
            f (Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))) ^ 2 +
          2 * (r₁ : ℝ) * ∑ x ∈ W, ∑ m ∈ shiftSet, ∑ t : Fin (L i),
            if (x k i).val - m ≤ t.val ∧ t.val < (x k i).val
            then edgeDiffSq f (Function.update x k (Function.update (x k) i t)) k i else 0) := by
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ x ∈ W, (r₁ : ℝ)⁻¹ * ∑ m ∈ shiftSet, _ := Finset.sum_le_sum hpt
        _ = _ := by rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdens : ∑ x ∈ W, ∑ m ∈ shiftSet,
          f (Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))) ^ 2 ≤
        (s : ℝ) * ∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0 := by
      let mapD : (Fin p → Box3 L) × ℕ → (Fin p → Box3 L) := fun ⟨x, m⟩ =>
        Function.update x k (setCoord (x k) i ((x k i).val - m) (by have := (x k i).isLt; omega))
      have hinjD : ∀ x ∈ W, ∀ m ∈ shiftSet, Function.Injective (mapD (x, m)) := by
        intro x hx m hm a b hab
        have hW := (Finset.mem_filter.mp hx).2
        have hm' := Finset.mem_Icc.mp hm
        have hxi_ge : r₁ ≤ (x k i).val := by have := hstrip i; have := hinward i; have := hW.2.2; omega
        by_cases ha : a = k <;> by_cases hb : b = k
        · rw [ha, hb]
        · subst ha; simp only [mapD, Function.update_self, Function.update_of_ne hb] at hab
          exfalso; apply hW.2.1; refine ⟨hW.1, a, b, Ne.symm hb, (distInf_le_iff _ _ _).mpr fun c => ?_⟩
          rw [← hab]; by_cases hc : c = i
          · subst hc; simp only [setCoord_self]; unfold natDist; omega
          · simp [setCoord, hc, natDist_self]
        · subst hb; simp only [mapD, Function.update_self, Function.update_of_ne ha] at hab
          exfalso; apply hW.2.1; refine ⟨hW.1, b, a, Ne.symm ha, (distInf_le_iff _ _ _).mpr fun c => ?_⟩
          rw [hab]; by_cases hc : c = i
          · subst hc; simp only [setCoord_self]; unfold natDist; omega
          · simp [setCoord, hc, natDist_self]
        · simp only [mapD, Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hW.1 hab
      let Ddom := W ×ˢ shiftSet
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Ddom)
        (t := Finset.univ.filter fun x' : Fin p → Box3 L => Function.Injective x')
        (g := mapD) (fun ⟨x, m⟩ hxm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hinjD x (Finset.mem_product.mp hxm).1 m (Finset.mem_product.mp hxm).2⟩)
        (fun q => f (mapD q) ^ 2)).symm
      rw [← Finset.sum_product', hfib, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun x' _ => ?_
      rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hcard : (Ddom.filter fun q => mapD q = x').card ≤ s := by
        have hinj : Set.InjOn (fun q : (Fin p → Box3 L) × ℕ => (q.1 k i).val)
            (↑(Ddom.filter fun q => mapD q = x')) := by
          rintro ⟨x₁, m₁⟩ h1 ⟨x₂, m₂⟩ h2 hvi
          have he1 := (Finset.mem_filter.mp h1).2
          have he2 := (Finset.mem_filter.mp h2).2
          have hW1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
          have hm1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
          have hm2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
          have hxk : x₁ k = x₂ k := funext fun c => by
            by_cases hc : c = i
            · subst hc; exact Fin.ext hvi
            · have := congr_fun (congr_fun (he1.trans he2.symm) k) c
              simpa [mapD, setCoord, hc] using this
          have hx_eq : x₁ = x₂ := funext fun j => by
            by_cases hj : j = k
            · subst hj; exact hxk
            · have := congr_fun (he1.trans he2.symm) j; simpa [mapD, Function.update_of_ne hj] using this
          subst hx_eq
          have hsub : (x₁ k i).val - m₁ = (x₁ k i).val - m₂ := by
            have := congr_arg Fin.val (congr_fun (congr_fun (he1.trans he2.symm) k) i)
            dsimp only [mapD] at this
            simpa only [Function.update_self, setCoord_self] using this
          have hxi : r₁ ≤ (x₁ k i).val := by
            have hs1 := hstrip i; have hi1 := hinward i; have hw1 : G i * s ≤ (x₁ k i).val := hW1.2.2; omega
          exact Prod.ext rfl (by omega)
        have hsub : (Ddom.filter fun q => mapD q = x').image (fun q => (q.1 k i).val) ⊆ Finset.Ico (G i * s) (G i * s + s) := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨x, m⟩, hq, rfl⟩
          have hW := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).2
          exact Finset.mem_Ico.mpr ⟨hW.2.2, lt_of_lt_of_le (x k i).isLt (hstrip i)⟩
        exact (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega))
      exact_mod_cast hcard
    have heng : ∑ x ∈ W, ∑ m ∈ shiftSet, ∑ t : Fin (L i),
          (if (x k i).val - m ≤ t.val ∧ t.val < (x k i).val
           then edgeDiffSq f (Function.update x k (Function.update (x k) i t)) k i else 0) ≤
        (s : ℝ) * (r₁ : ℝ) * ∑ w : Fin p → Box3 L, edgeDiffSq f w k i := by
      let Edom := ((W ×ˢ shiftSet) ×ˢ (Finset.univ : Finset (Fin (L i)))).filter
        fun ⟨⟨x, m⟩, t⟩ => (x k i).val - m ≤ t.val ∧ t.val < (x k i).val
      let mapE : ((Fin p → Box3 L) × ℕ) × Fin (L i) → (Fin p → Box3 L) := fun ⟨⟨x, _⟩, t⟩ =>
        Function.update x k (Function.update (x k) i t)
      have hLHS : ∑ x ∈ W, ∑ m ∈ shiftSet, ∑ t : Fin (L i),
            (if (x k i).val - m ≤ t.val ∧ t.val < (x k i).val
             then edgeDiffSq f (Function.update x k (Function.update (x k) i t)) k i else 0) =
          ∑ q ∈ Edom, edgeDiffSq f (mapE q) k i := by
        rw [show ∑ q ∈ Edom, edgeDiffSq f (mapE q) k i =
            ∑ q ∈ (W ×ˢ shiftSet) ×ˢ (Finset.univ : Finset (Fin (L i))),
              if (q.1.1 k i).val - q.1.2 ≤ q.2.val ∧ q.2.val < (q.1.1 k i).val
              then edgeDiffSq f (mapE q) k i else 0 from Finset.sum_filter _ _,
            Finset.sum_product, Finset.sum_product]
      rw [hLHS, ← Finset.sum_fiberwise_of_maps_to (s := Edom) (t := Finset.univ) (g := mapE) (fun _ _ => Finset.mem_univ _),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (edgeDiffSq_nonneg _ _ _ _)
      have hcard : (Edom.filter fun q => mapE q = w).card ≤ s * r₁ := by
        have hinj : Set.InjOn (fun q : ((Fin p → Box3 L) × ℕ) × Fin (L i) => ((q.1.1 k i).val, q.1.2))
            (↑(Edom.filter fun q => mapE q = w)) := by
          rintro ⟨⟨x₁, m₁⟩, t₁⟩ h1 ⟨⟨x₂, m₂⟩, t₂⟩ h2 hp2
          have he1 := (Finset.mem_filter.mp h1).2
          have he2 := (Finset.mem_filter.mp h2).2
          have hvi : (x₁ k i).val = (x₂ k i).val := congr_arg Prod.fst hp2
          have hm_eq : m₁ = m₂ := congr_arg Prod.snd hp2
          subst hm_eq
          have hxk : x₁ k = x₂ k := funext fun c => by
            by_cases hc : c = i
            · subst hc; exact Fin.ext hvi
            · have := congr_fun (congr_fun (he1.trans he2.symm) k) c
              simpa [mapE, Function.update_of_ne hc] using this
          have hx_eq : x₁ = x₂ := funext fun j => by
            by_cases hj : j = k
            · subst hj; exact hxk
            · have := congr_fun (he1.trans he2.symm) j; simpa [mapE, Function.update_of_ne hj] using this
          subst hx_eq
          have ht_eq : t₁ = t₂ := by
            have := congr_fun (congr_fun (he1.trans he2.symm) k) i; simpa [mapE] using this
          subst ht_eq; rfl
        have hsub : (Edom.filter fun q => mapE q = w).image (fun q => ((q.1.1 k i).val, q.1.2)) ⊆
            Finset.Ico (G i * s) (G i * s + s) ×ˢ shiftSet := by
          intro ⟨v, m⟩ hvm; rcases Finset.mem_image.mp hvm with ⟨⟨⟨x, m'⟩, t⟩, hq, hpe⟩
          have hv : (x k i).val = v := congr_arg Prod.fst hpe
          have hm' : m' = m := congr_arg Prod.snd hpe
          subst hv; subst hm'
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          have hW := (Finset.mem_filter.mp (Finset.mem_product.mp hmem.1).1).2
          exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hW.2.2, lt_of_lt_of_le (x k i).isLt (hstrip i)⟩,
            (Finset.mem_product.mp hmem.1).2⟩
        exact (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_card hsub).trans
          (by rw [Finset.card_product, Nat.card_Ico, hshift_card, Nat.add_sub_cancel_left]))
      exact_mod_cast hcard
    have h1 := hsum_sp.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hdens (by norm_num))
        (mul_le_mul_of_nonneg_left heng (by positivity))) (by positivity))
    calc _ ≤ (r₁ : ℝ)⁻¹ * (2 * ((s : ℝ) * ∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
              2 * (r₁ : ℝ) * ((s : ℝ) * (r₁ : ℝ) * ∑ w, edgeDiffSq f w k i)) := h1
      _ = 2 * ((s : ℝ) / (r₁ : ℝ)) * (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
          2 * ((s : ℝ) * (r₁ : ℝ)) * ∑ w, edgeDiffSq f w k i := by field_simp [hr_pos.ne']
  calc ∑ x : Fin p → Box3 L, (if BdyConf G s r₁ x then f x ^ 2 else 0)
      ≤ ∑ x : Fin p → Box3 L, ∑ k : Fin p, ∑ i : Fin 3, if WitB k i x then f x ^ 2 else 0 :=
        Finset.sum_le_sum fun x _ => by
          by_cases hb : BdyConf G s r₁ x
          · rw [ite_eq_left hb]; rcases hb.2.2 with ⟨k, i, hki⟩
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ k))
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ i))
            rw [ite_eq_left ⟨hb.1, hb.2.1, hki⟩]
          · rw [ite_eq_right hb]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    _ = ∑ k : Fin p, ∑ i : Fin 3, ∑ x : Fin p → Box3 L, if WitB k i x then f x ^ 2 else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ ≤ ∑ k : Fin p, ∑ i : Fin 3,
          (2 * ((s : ℝ) / (r₁ : ℝ)) * (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
           2 * ((s : ℝ) * (r₁ : ℝ)) * ∑ w, edgeDiffSq f w k i) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hsingle k i
    _ ≤ 6 * (p : ℝ) * ((s : ℝ) / (r₁ : ℝ)) * (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) +
        6 * (p : ℝ) * ((s : ℝ) * (r₁ : ℝ)) * rawEnergyP f := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [rawEnergyP]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hsr : 0 ≤ (s : ℝ) * (r₁ : ℝ) := by positivity
        have he_nn : 0 ≤ ∑ k : Fin p, ∑ i : Fin 3, ∑ w : Fin p → Box3 L, edgeDiffSq f w k i :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeDiffSq_nonneg _ _ _ _
        have hm_nn : 0 ≤ ∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have h1 : (p : ℝ) * (3 * (2 * ((s : ℝ) / (r₁ : ℝ)) *
              (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0))) =
            6 * (p : ℝ) * ((s : ℝ) / (r₁ : ℝ)) *
              (∑ x' : Fin p → Box3 L, if Function.Injective x' then f x' ^ 2 else 0) := by ring
        have h2 : 2 * ((s : ℝ) * (r₁ : ℝ)) * ∑ k : Fin p, ∑ i : Fin 3, ∑ w : Fin p → Box3 L, edgeDiffSq f w k i ≤
            6 * (p : ℝ) * ((s : ℝ) * (r₁ : ℝ)) * ∑ k : Fin p, ∑ i : Fin 3, ∑ w : Fin p → Box3 L, edgeDiffSq f w k i := by
          exact mul_le_mul_of_nonneg_right (by nlinarith) he_nn
        linarith [h1, h2]

/-! ### Part 6b-2: `p`-Particle Coarse-Cube Poincaré Inequality -/

/-- Coarse cube `Q(c, s) ⊆ Box3 L` for `c : GridPt G`. -/
def coarseCube {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} (s : ℕ) (hGs : ∀ i, G i * s ≤ L i) (c : GridPt G) : Finset (Box3 L) :=
  Finset.univ.filter fun u => ∀ i : Fin 3, (c i).val * s ≤ (u i).val ∧ (u i).val < ((c i).val + 1) * s

lemma coarseCube_card {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} (s : ℕ) (hGs : ∀ i, G i * s ≤ L i) (c : GridPt G) :
    (coarseCube s hGs c).card = s ^ 3 := by
  have heq : coarseCube s hGs c = Fintype.piFinset fun i : Fin 3 =>
      (Finset.univ : Finset (Fin (L i))).filter fun t => (c i).val * s ≤ t.val ∧ t.val < ((c i).val + 1) * s := by
    ext u; simp [coarseCube, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]
  have h1 : ∀ i : Fin 3, ((Finset.univ : Finset (Fin (L i))).filter fun t => (c i).val * s ≤ t.val ∧ t.val < ((c i).val + 1) * s).card = s := fun i => by
    have hbd : ((c i).val + 1) * s ≤ L i :=
      (Nat.mul_le_mul_right s (c i).isLt).trans (hGs i)
    exact (Finset.card_bij (fun t _ => t.val) (fun t ht => Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun v hv => ⟨⟨v, lt_of_lt_of_le (Finset.mem_Ico.mp hv).2 hbd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hv⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; simp [Nat.add_mul])
  simp_rw [h1]; simp

/-- Good `p`-particle configurations in `∏ k, Q(c k, s)`: pairwise `L_∞` distance `> 2 * (p + 1)`. -/
def GoodCubeConf {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} (s : ℕ) (p : ℕ) (c : Fin p → GridPt G)
    (x : Fin p → Box3 L) : Prop :=
  (∀ k : Fin p, ∀ i : Fin 3, (c k i).val * s ≤ (x k i).val ∧ (x k i).val < ((c k i).val + 1) * s) ∧
  (∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → 2 * (p + 1) < distInf (x j₁) (x j₂))

lemma goodCubeConf_injective {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} {s p : ℕ} {c : Fin p → GridPt G}
    {x : Fin p → Box3 L} (hx : GoodCubeConf s p c x) : Function.Injective x := by
  intro j₁ j₂ h; by_contra hne
  have := hx.2 j₁ j₂ hne; rw [h, distInf_self] at this; omega

/-- Helper: count bad pairs inside `∏ k, Q(c k, s)` with `distInf (x j₁) (x j₂) ≤ R`. -/
lemma card_cube_bad_le {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} (s : ℕ) (hGs : ∀ i, G i * s ≤ L i)
    (p R : ℕ) (c : Fin p → GridPt G) :
    ((Fintype.piFinset fun k : Fin p => coarseCube s hGs (c k)).filter
      fun x => ∃ j₁ j₂ : Fin p, j₁ ≠ j₂ ∧ distInf (x j₁) (x j₂) ≤ R).card ≤
    p * p * (2 * R + 1) ^ 3 * s ^ (3 * (p - 1)) := by
  let Qp := Fintype.piFinset fun k : Fin p => coarseCube s hGs (c k)
  let Bpair (j₁ j₂ : Fin p) : Finset (Fin p → Box3 L) :=
    Qp.filter fun x => j₁ ≠ j₂ ∧ distInf (x j₁) (x j₂) ≤ R
  have hsub : (Qp.filter fun x => ∃ j₁ j₂ : Fin p, j₁ ≠ j₂ ∧ distInf (x j₁) (x j₂) ≤ R) ⊆
      Finset.univ.biUnion fun q : Fin p × Fin p => Bpair q.1 q.2 := fun x hx => by
    rcases (Finset.mem_filter.mp hx).2 with ⟨j₁, j₂, hne, hd⟩
    exact Finset.mem_biUnion.mpr ⟨(j₁, j₂), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hne, hd⟩⟩
  have hpair_bd : ∀ j₁ j₂ : Fin p, (Bpair j₁ j₂).card ≤ (2 * R + 1) ^ 3 * s ^ (3 * (p - 1)) := by
    intro j₁ j₂
    by_cases hne : j₁ = j₂
    · subst hne; have : Bpair j₁ j₁ = ∅ := by ext x; simp [Bpair]
      rw [this, Finset.card_empty]; exact Nat.zero_le _
    · let rest := Fintype.piFinset fun k : {k : Fin p // k ≠ j₁} => coarseCube s hGs (c k.1)
      let ball := fun (y : {k : Fin p // k ≠ j₁} → Box3 L) =>
        (Finset.univ : Finset (Box3 L)).filter fun u => distInf u (y ⟨j₂, Ne.symm hne⟩) ≤ R
      let emb : (Σ y : {k : Fin p // k ≠ j₁} → Box3 L, Box3 L) → (Fin p → Box3 L) := fun ⟨y, u⟩ k =>
        if hk : k = j₁ then u else y ⟨k, hk⟩
      have hcov : Bpair j₁ j₂ ⊆ (rest.sigma ball).image emb := fun x hx => by
        have hx' := Finset.mem_filter.mp hx
        have hQp := Fintype.mem_piFinset.mp hx'.1
        refine Finset.mem_image.mpr ⟨⟨fun k => x k.1, x j₁⟩,
          Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun k => hQp k.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.2.2⟩⟩,
          funext fun k => by dsimp only [emb]; split_ifs with h <;> [rw [h]; rfl]⟩
      have hrc : rest.card = s ^ (3 * (p - 1)) := by
        rw [Fintype.card_piFinset]
        simp_rw [coarseCube_card s hGs]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique, ← pow_mul]
      calc (Bpair j₁ j₂).card ≤ ((rest.sigma ball).image emb).card := Finset.card_le_card hcov
        _ ≤ (rest.sigma ball).card := Finset.card_image_le
        _ = ∑ y ∈ rest, (ball y).card := Finset.card_sigma rest ball
        _ ≤ ∑ _y ∈ rest, (2 * R + 1) ^ 3 := Finset.sum_le_sum fun y _ => card_box_within _ R
        _ = rest.card * (2 * R + 1) ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ = (2 * R + 1) ^ 3 * s ^ (3 * (p - 1)) := by rw [hrc, mul_comm]
  calc _ ≤ (Finset.univ.biUnion fun q : Fin p × Fin p => Bpair q.1 q.2).card := Finset.card_le_card hsub
    _ ≤ ∑ q : Fin p × Fin p, (Bpair q.1 q.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _q : Fin p × Fin p, ((2 * R + 1) ^ 3 * s ^ (3 * (p - 1))) := Finset.sum_le_sum fun q _ => hpair_bd q.1 q.2
    _ = p * p * (2 * R + 1) ^ 3 * s ^ (3 * (p - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; ring

/-- Helper: find a value in `[lo, lo + s)` within distance `p` of `a` avoiding a set of `< p + 1` forbidden naturals. -/
private lemma exists_clean_shift {lo s a p : ℕ} (ha1 : lo ≤ a) (ha2 : a < lo + s) (h2p : 2 * p ≤ s)
    (forb : Finset ℕ) (hforb : forb.card ≤ p) :
    ∃ v : ℕ, lo ≤ v ∧ v < lo + s ∧ natDist v a ≤ p ∧ v ∉ forb := by
  let S : Finset ℕ := if a + p < lo + s then (Finset.range (p + 1)).image (fun m => a + m)
    else (Finset.range (p + 1)).image (fun m => a - m)
  have hS_sub : ∀ v ∈ S, lo ≤ v ∧ v < lo + s ∧ natDist v a ≤ p := by
    intro v hv; dsimp only [S] at hv; split_ifs at hv with h
    · rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      have := Finset.mem_range.mp hm; refine ⟨by omega, by omega, by unfold natDist; omega⟩
    · rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      have := Finset.mem_range.mp hm; refine ⟨by omega, by omega, by unfold natDist; omega⟩
  have hS_card : S.card = p + 1 := by
    dsimp only [S]; split_ifs with h
    · rw [Finset.card_image_of_injOn (fun _ _ _ _ he => by omega), Finset.card_range]
    · rw [Finset.card_image_of_injOn (fun m₁ hm₁ m₂ hm₂ he => by
        have := Finset.mem_range.mp hm₁; have := Finset.mem_range.mp hm₂; omega), Finset.card_range]
  have hne : (S \ forb).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_inter S forb
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := forb))
    omega)
  rcases hne with ⟨v, hv⟩
  have hvS := (Finset.mem_sdiff.mp hv).1
  exact ⟨v, (hS_sub v hvS).1, (hS_sub v hvS).2.1, (hS_sub v hvS).2.2, (Finset.mem_sdiff.mp hv).2⟩

private lemma goodZ2_card_lb {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} {s p : ℕ}
    (hp : 1 ≤ p) (hs : 20 * p * p ≤ s) (hGs : ∀ i, G i * s ≤ L i)
    (c : Fin p → GridPt G) (shiftOf : (Fin p → Box3 L) → Fin p → Box3 L)
    (x y : Fin p → Box3 L) :
    let Qp : Finset (Fin p → Box3 L) := Fintype.piFinset fun k => coarseCube s hGs (c k)
    let GoodZ (w : Fin p → Box3 L) : Finset (Fin p → Box3 L) :=
      Qp.filter fun z =>
        (∀ k j : Fin p, ∀ i : Fin 3, (z k i).val ≠ (w j i).val) ∧
        (∀ k j : Fin p, (z k 1).val ≠ (shiftOf w j 1).val ∧ (z k 2).val ≠ (shiftOf w j 2).val) ∧
        (∀ k₁ k₂ : Fin p, k₁ ≠ k₂ → ∀ i : Fin 3, (z k₁ i).val ≠ (z k₂ i).val)
    ((s : ℝ) ^ (3 * p)) / 4 ≤ (((GoodZ x ∩ GoodZ y).card : ℝ)) := by
  intro Qp GoodZ
  have hs_pos : 0 < s := by nlinarith
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hQ_bd : ∀ (k : Fin p) (i : Fin 3), ((c k i).val + 1) * s ≤ L i := fun k i =>
    (Nat.mul_le_mul_right s (c k i).isLt).trans (hGs i)
  have hcard_ax : ∀ (i : Fin 3) (forb : Fin p → Finset ℕ), (∀ k, (forb k).card ≤ 4 * p) →
      ((Fintype.piFinset fun k : Fin p => (Finset.univ : Finset (Fin (L i))).filter fun t =>
        (c k i).val * s ≤ t.val ∧ t.val < ((c k i).val + 1) * s ∧ t.val ∉ forb k).filter
        fun g => Function.Injective (fun k => (g k).val)).card ≥ (s - 5 * p) ^ p := by
    intro i forb hfc
    have hseq : ∀ (m : ℕ) (hm : m ≤ p),
        ((Fintype.piFinset fun k : Fin m => (Finset.univ : Finset (Fin (L i))).filter fun t =>
          (c ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ i).val * s ≤ t.val ∧
          t.val < ((c ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ i).val + 1) * s ∧
          t.val ∉ forb ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).filter
          fun g => Function.Injective (fun k => (g k).val)).card ≥ (s - 5 * p) ^ m := by
      intro m; induction m with
      | zero =>
        intro _
        have : (Fintype.piFinset fun k : Fin 0 => (Finset.univ : Finset (Fin (L i))).filter fun t =>
            (c ⟨k.val, by omega⟩ i).val * s ≤ t.val ∧ t.val < ((c ⟨k.val, by omega⟩ i).val + 1) * s ∧
            t.val ∉ forb ⟨k.val, by omega⟩).filter (fun g => Function.Injective (fun k => (g k).val)) =
            Finset.univ := by ext g; simp [Function.Injective]
        rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero, pow_zero]
      | succ m ih =>
        intro hm
        let prev := (Fintype.piFinset fun k : Fin m => (Finset.univ : Finset (Fin (L i))).filter fun t =>
          (c ⟨k.val, by omega⟩ i).val * s ≤ t.val ∧ t.val < ((c ⟨k.val, by omega⟩ i).val + 1) * s ∧
          t.val ∉ forb ⟨k.val, by omega⟩).filter (fun g => Function.Injective (fun k => (g k).val))
        let extSet := fun (g : Fin m → Fin (L i)) =>
          (Finset.univ : Finset (Fin (L i))).filter fun t =>
            (c ⟨m, hm⟩ i).val * s ≤ t.val ∧ t.val < ((c ⟨m, hm⟩ i).val + 1) * s ∧
            t.val ∉ forb ⟨m, hm⟩ ∧ t.val ∉ Finset.univ.image (fun k : Fin m => (g k).val)
        let mk := fun (q : Σ _ : Fin m → Fin (L i), Fin (L i)) (k : Fin (m + 1)) =>
          if hk : k.val < m then q.1 ⟨k.val, hk⟩ else q.2
        have hsub : (prev.sigma extSet).image mk ⊆
            (Fintype.piFinset fun k : Fin (m + 1) => (Finset.univ : Finset (Fin (L i))).filter fun t =>
              (c ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ i).val * s ≤ t.val ∧
              t.val < ((c ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ i).val + 1) * s ∧
              t.val ∉ forb ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).filter
              fun g => Function.Injective (fun k => (g k).val) := fun g' hg' => by
          rcases Finset.mem_image.mp hg' with ⟨⟨g, t⟩, hgt, rfl⟩
          have hg := Finset.mem_filter.mp (Finset.mem_sigma.mp hgt).1
          have ht := (Finset.mem_filter.mp (Finset.mem_sigma.mp hgt).2).2
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, fun k₁ k₂ heq => ?_⟩
          · dsimp only [mk]; split_ifs with hk
            · exact Fintype.mem_piFinset.mp hg.1 ⟨k.val, hk⟩
            · have hk_eq : k.val = m := by have := k.isLt; omega
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩ <;> simp only [hk_eq]
              · exact ht.1
              · exact ht.2.1
              · exact ht.2.2.1
          · dsimp only [mk] at heq
            by_cases h1 : k₁.val < m
            · by_cases h2 : k₂.val < m
              · simp only [h1, h2, ↓reduceDIte] at heq
                have hv := congr_arg Fin.val (hg.2 heq); dsimp only at hv; exact Fin.ext hv
              · simp only [h1, h2, ↓reduceDIte] at heq
                exfalso; exact ht.2.2.2 (Finset.mem_image.mpr ⟨⟨k₁.val, h1⟩, Finset.mem_univ _, heq⟩)
            · by_cases h2 : k₂.val < m
              · simp only [h1, h2, ↓reduceDIte] at heq
                exfalso; exact ht.2.2.2 (Finset.mem_image.mpr ⟨⟨k₂.val, h2⟩, Finset.mem_univ _, heq.symm⟩)
              · exact Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega)
        have hinj_mk : Set.InjOn mk (↑(prev.sigma extSet)) := by
          rintro ⟨g₁, t₁⟩ _ ⟨g₂, t₂⟩ _ heq
          have hg_eq : g₁ = g₂ := funext fun k => by
            have := congr_fun heq ⟨k.val, by omega⟩; simpa [mk, k.isLt] using this
          have ht_eq : t₁ = t₂ := by
            have := congr_fun heq ⟨m, by omega⟩; simpa [mk] using this
          subst hg_eq; subst ht_eq; rfl
        have hext_card : ∀ g ∈ prev, s - 5 * p ≤ (extSet g).card := fun g _ => by
          let base := (Finset.univ : Finset (Fin (L i))).filter fun t =>
            (c ⟨m, hm⟩ i).val * s ≤ t.val ∧ t.val < ((c ⟨m, hm⟩ i).val + 1) * s
          have hbase_c : base.card = s := by
            have hbd := hQ_bd ⟨m, hm⟩ i
            exact (Finset.card_bij (fun t _ => t.val) (fun t ht => Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun v hv => ⟨⟨v, lt_of_lt_of_le (Finset.mem_Ico.mp hv).2 hbd⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hv⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; simp [Nat.add_mul])
          let bad := forb ⟨m, hm⟩ ∪ Finset.univ.image (fun k : Fin m => (g k).val)
          have hbad_c : bad.card ≤ 5 * p :=
            (Finset.card_union_le _ _).trans (by
              have h1 := hfc ⟨m, hm⟩
              have h2 : (Finset.univ.image (fun k : Fin m => (g k).val)).card ≤ m :=
                Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
              omega)
          have hcov : base.filter (fun t => t.val ∉ bad) ⊆ extSet g := fun t ht => by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
            have h2 := (Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2,
              fun h => h2 (Finset.mem_union_left _ h), fun h => h2 (Finset.mem_union_right _ h)⟩
          have hdiff : base.card - bad.card ≤ (base.filter fun t => t.val ∉ bad).card := by
            have h1 : base = base.filter (fun t => t.val ∉ bad) ∪ base.filter (fun t => t.val ∈ bad) := by
              ext t; by_cases ht : t ∈ base <;> by_cases hb : t.val ∈ bad <;> simp [ht, hb]
            have h2 : (base.filter fun t => t.val ∈ bad).card ≤ bad.card :=
              Finset.card_le_card_of_injOn Fin.val (fun t ht => (Finset.mem_filter.mp ht).2)
                (fun _ _ _ _ h => Fin.ext h)
            have h3 := Finset.card_union_le (base.filter fun t => t.val ∉ bad) (base.filter fun t => t.val ∈ bad)
            rw [← h1] at h3; omega
          calc s - 5 * p ≤ base.card - bad.card := by omega
            _ ≤ (base.filter fun t => t.val ∉ bad).card := hdiff
            _ ≤ (extSet g).card := Finset.card_le_card hcov
        calc (s - 5 * p) ^ (m + 1) = (s - 5 * p) ^ m * (s - 5 * p) := pow_succ _ _
          _ ≤ prev.card * (s - 5 * p) := Nat.mul_le_mul_right _ (ih (by omega))
          _ = ∑ _g ∈ prev, (s - 5 * p) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ g ∈ prev, (extSet g).card := Finset.sum_le_sum hext_card
          _ = (prev.sigma extSet).card := (Finset.card_sigma prev extSet).symm
          _ = ((prev.sigma extSet).image mk).card := (Finset.card_image_of_injOn hinj_mk).symm
          _ ≤ _ := Finset.card_le_card hsub
    exact hseq p le_rfl
  let forbOf : Fin 3 → Fin p → Finset ℕ := fun i _ =>
    if i = 0 then Finset.univ.image (fun j => (x j 0).val) ∪ Finset.univ.image (fun j => (y j 0).val)
    else Finset.univ.image (fun j => (x j i).val) ∪ Finset.univ.image (fun j => (y j i).val) ∪
         Finset.univ.image (fun j => (shiftOf x j i).val) ∪ Finset.univ.image (fun j => (shiftOf y j i).val)
  have hf_card : ∀ i k, (forbOf i k).card ≤ 4 * p := fun i _ => by
    dsimp only [forbOf]; split_ifs
    · calc _ ≤ (Finset.univ.image (fun j => (x j 0).val)).card + (Finset.univ.image (fun j => (y j 0).val)).card := Finset.card_union_le _ _
        _ ≤ p + p := Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
        _ ≤ 4 * p := by omega
    · calc _ ≤ ((Finset.univ.image (fun j => (x j i).val) ∪ Finset.univ.image (fun j => (y j i).val) ∪ Finset.univ.image (fun j => (shiftOf x j i).val)).card) +
            (Finset.univ.image (fun j => (shiftOf y j i).val)).card := Finset.card_union_le _ _
        _ ≤ (Finset.univ.image (fun j => (x j i).val) ∪ Finset.univ.image (fun j => (y j i).val)).card +
            (Finset.univ.image (fun j => (shiftOf x j i).val)).card + (Finset.univ.image (fun j => (shiftOf y j i).val)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (Finset.univ.image (fun j => (x j i).val)).card + (Finset.univ.image (fun j => (y j i).val)).card +
            (Finset.univ.image (fun j => (shiftOf x j i).val)).card + (Finset.univ.image (fun j => (shiftOf y j i).val)).card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ p + p + p + p := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
            (Finset.card_image_le.trans (by simp))) (Finset.card_image_le.trans (by simp))
        _ = 4 * p := by omega
  let Ax (i : Fin 3) := (Fintype.piFinset fun k : Fin p => (Finset.univ : Finset (Fin (L i))).filter fun t =>
    (c k i).val * s ≤ t.val ∧ t.val < ((c k i).val + 1) * s ∧ t.val ∉ forbOf i k).filter
    fun g => Function.Injective (fun k => (g k).val)
  let eAx : ((i : Fin 3) → (Fin p → Fin (L i))) ≃ (Fin p → Box3 L) :=
    { toFun := fun g k i => g i k
      invFun := fun z i k => z k i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsub_Z : (Fintype.piFinset Ax).image eAx ⊆ GoodZ x ∩ GoodZ y := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩
    have hg' := fun i => Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg i)
    have hbd : ∀ k i, (c k i).val * s ≤ (g i k).val ∧ (g i k).val < ((c k i).val + 1) * s := fun k i => by
      have := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hg' i).1 k)).2; exact ⟨this.1, this.2.1⟩
    have hnf : ∀ k i, (g i k).val ∉ forbOf i k := fun k i =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hg' i).1 k)).2.2.2
    have hmemQ : eAx g ∈ Qp := Fintype.mem_piFinset.mpr fun k => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd k⟩
    have hinj : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i, (g i k₁).val ≠ (g i k₂).val := fun k₁ k₂ hne i heq => hne ((hg' i).2 heq)
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hmemQ, ?_, ?_, hinj⟩, Finset.mem_filter.mpr ⟨hmemQ, ?_, ?_, hinj⟩⟩
    · intro k j i heq; apply hnf k i; dsimp only [forbOf]
      split_ifs with hi
      · subst hi; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)))
    · intro k j; exact ⟨
        fun heq => hnf k 1 (by dsimp only [forbOf]; simp only [Fin.one_eq_zero_iff]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩))),
        fun heq => hnf k 2 (by dsimp only [forbOf]; simp only [Fin.reduceEq, ↓reduceIte]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)))⟩
    · intro k j i heq; apply hnf k i; dsimp only [forbOf]
      split_ifs with hi
      · subst hi; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)))
    · intro k j; exact ⟨
        fun heq => hnf k 1 (by dsimp only [forbOf]; simp only [Fin.one_eq_zero_iff]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)),
        fun heq => hnf k 2 (by dsimp only [forbOf]; simp only [Fin.reduceEq, ↓reduceIte]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩))⟩
  have hnat : (s - 5 * p) ^ (3 * p) ≤ (GoodZ x ∩ GoodZ y).card := by
    calc (s - 5 * p) ^ (3 * p) = ∏ _i : Fin 3, (s - 5 * p) ^ p := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]; ring_nf
      _ ≤ ∏ i : Fin 3, (Ax i).card := by gcongr with i _; exact hcard_ax i (forbOf i) (hf_card i)
      _ = (Fintype.piFinset Ax).card := (Fintype.card_piFinset Ax).symm
      _ = ((Fintype.piFinset Ax).image eAx).card := (Finset.card_image_of_injective _ eAx.injective).symm
      _ ≤ (GoodZ x ∩ GoodZ y).card := Finset.card_le_card hsub_Z
  have hbern : ∀ (u : ℝ) (n : ℕ), 0 ≤ u → u ≤ 1 → 1 - (n : ℝ) * u ≤ (1 - u) ^ n := fun u n hu0 hu1 => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; push_cast
      have := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - u)
      nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℝ) n]
  have hratio : (1 / 4 : ℝ) ≤ (1 - 5 * (p : ℝ) / (s : ℝ)) ^ (3 * p) := by
    have h1 : 5 * (p : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs_r_pos).mpr (by exact_mod_cast (by nlinarith : 5 * p ≤ s))
    have h2 := hbern (5 * (p : ℝ) / (s : ℝ)) (3 * p) (by positivity) h1
    have h3 : ((3 * p : ℕ) : ℝ) * (5 * (p : ℝ) / (s : ℝ)) ≤ 3 / 4 := by
      rw [show ((3 * p : ℕ) : ℝ) * (5 * (p : ℝ) / (s : ℝ)) = 15 * (p : ℝ) ^ 2 / (s : ℝ) by push_cast; ring,
        div_le_div_iff₀ hs_r_pos (by norm_num)]
      have : (20 : ℝ) * (p : ℝ) * (p : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith
    linarith
  calc (s : ℝ) ^ (3 * p) / 4 = (1 / 4 : ℝ) * (s : ℝ) ^ (3 * p) := by ring
    _ ≤ (1 - 5 * (p : ℝ) / (s : ℝ)) ^ (3 * p) * (s : ℝ) ^ (3 * p) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = ((s : ℝ) - 5 * (p : ℝ)) ^ (3 * p) := by rw [← mul_pow]; congr 1; field_simp [hs_r_pos.ne']
    _ = (((s - 5 * p) ^ (3 * p) : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_sub (by nlinarith : 5 * p ≤ s)]; push_cast; rfl
    _ ≤ ((GoodZ x ∩ GoodZ y).card : ℝ) := by exact_mod_cast hnat

private def mixConf {L : Fin 3 → ℕ} {p : ℕ} (x z : Fin p → Box3 L) (k : ℕ) : Fin p → Box3 L :=
  fun m => if m.val < k then z m else x m

private lemma poincare_seg_sum_le {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} {s p : ℕ} (hGs : ∀ i, G i * s ≤ L i)
    (c : Fin p → GridPt G) (f : (Fin p → Box3 L) → ℝ) (k : Fin p)
    (dom : Finset (Σ _ : Fin p → Box3 L, Fin p → Box3 L))
    (hdom_mem : ∀ q ∈ dom, q.1 ∈ (Fintype.piFinset fun j => coarseCube s hGs (c j)) ∧
      q.2 ∈ (Fintype.piFinset fun j => coarseCube s hGs (c j)))
    (d : Fin 3) (P : (Σ _ : Fin p → Box3 L, Fin p → Box3 L) → Fin (L d) → Prop)
    (g : (Σ _ : Fin p → Box3 L, Fin p → Box3 L) → Fin (L d) → Box3 L) (M : ℕ)
    (hmem_g : ∀ q ∈ dom, ∀ t : Fin (L d), P q t → g q t ∈ coarseCube s hGs (c k))
    (hfib_bd : ∀ w ∈ (Fintype.piFinset fun j => coarseCube s hGs (c j)),
      ((dom.sigma fun _ => (Finset.univ : Finset (Fin (L d)))).filter
        fun qt => P qt.1 qt.2 ∧ Function.update (mixConf qt.1.1 qt.1.2 k.val) k (g qt.1 qt.2) = w).card ≤ M) :
    (∑ q ∈ dom, ∑ t : Fin (L d), if P q t then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (g q t)) k d else 0) ≤
      (M : ℝ) * ∑ w ∈ (Fintype.piFinset fun j => coarseCube s hGs (c j)), edgeDiffSq f w k d := by
  let Qp : Finset (Fin p → Box3 L) := Fintype.piFinset fun j => coarseCube s hGs (c j)
  let S := (dom.sigma fun _ => (Finset.univ : Finset (Fin (L d)))).filter fun qt => P qt.1 qt.2
  let map := fun qt : Σ _ : Σ _ : Fin p → Box3 L, Fin p → Box3 L, Fin (L d) =>
    Function.update (mixConf qt.1.1 qt.1.2 k.val) k (g qt.1 qt.2)
  have hLHS : (∑ q ∈ dom, ∑ t : Fin (L d), if P q t then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (g q t)) k d else 0) =
      ∑ qt ∈ S, edgeDiffSq f (map qt) k d := by
    rw [show ∑ qt ∈ S, edgeDiffSq f (map qt) k d =
        ∑ qt ∈ dom.sigma fun _ => (Finset.univ : Finset (Fin (L d))), if P qt.1 qt.2 then edgeDiffSq f (map qt) k d else 0
      from Finset.sum_filter _ _, Finset.sum_sigma']
  have hmaps : ∀ qt ∈ S, map qt ∈ Qp := fun ⟨q, t⟩ hqt => by
    have hq := (Finset.mem_sigma.mp (Finset.mem_filter.mp hqt).1).1
    have hP := (Finset.mem_filter.mp hqt).2
    have ⟨hxQ, hzQ⟩ := hdom_mem q hq
    refine Fintype.mem_piFinset.mpr fun m => ?_
    by_cases hm : m = k
    · subst hm; simp only [map, Function.update_self]; exact hmem_g q hq t hP
    · simp only [map, Function.update_of_ne hm, mixConf]; split_ifs
      · exact Fintype.mem_piFinset.mp hzQ m
      · exact Fintype.mem_piFinset.mp hxQ m
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [Finset.sum_congr rfl fun qt hqt => by rw [(Finset.mem_filter.mp hqt).2], Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (edgeDiffSq_nonneg _ _ _ _)
  have hsub : S.filter (fun qt => map qt = w) ⊆
      (dom.sigma fun _ => (Finset.univ : Finset (Fin (L d)))).filter fun qt => P qt.1 qt.2 ∧ map qt = w := by
    intro qt hqt; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hqt).1).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hqt).1).2, (Finset.mem_filter.mp hqt).2⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (hfib_bd w hw)

private lemma poincare_recon {L : Fin 3 → ℕ} {p : ℕ} (k : Fin p)
    (w : Fin p → Box3 L) (q₁ q₂ : Σ _ : Fin p → Box3 L, Fin p → Box3 L)
    (hm1 : ∀ m, m ≠ k → mixConf q₁.1 q₁.2 k.val m = w m)
    (hm2 : ∀ m, m ≠ k → mixConf q₂.1 q₂.2 k.val m = w m)
    (hfr : (fun m : {m : Fin p // m ≠ k} => if m.1.val < k.val then q₁.1 m.1 else q₁.2 m.1) =
           (fun m : {m : Fin p // m ≠ k} => if m.1.val < k.val then q₂.1 m.1 else q₂.2 m.1))
    (hxk : q₁.1 k = q₂.1 k) (hzk : q₁.2 k = q₂.2 k) : q₁ = q₂ := by
  rcases q₁ with ⟨x₁, z₁⟩; rcases q₂ with ⟨x₂, z₂⟩
  have hx_eq : x₁ = x₂ := funext fun m => by
    by_cases hmk : m = k
    · subst hmk; exact hxk
    · by_cases hlt : m.val < k.val
      · have := congr_fun hfr ⟨m, hmk⟩; simpa [hlt] using this
      · have h1 := hm1 m hmk; have h2 := hm2 m hmk; simp [mixConf, hlt] at h1 h2; exact h1.trans h2.symm
  have hz_eq : z₁ = z₂ := funext fun m => by
    by_cases hmk : m = k
    · subst hmk; exact hzk
    · by_cases hlt : m.val < k.val
      · have h1 := hm1 m hmk; have h2 := hm2 m hmk; simp [mixConf, hlt] at h1 h2; exact h1.trans h2.symm
      · have := congr_fun hfr ⟨m, hmk⟩; simpa [hlt] using this
  subst hx_eq; subst hz_eq; rfl

private lemma poincare_seg_count_le {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} {s p : ℕ}
    (hp : 1 ≤ p) (hs : 20 * p * p ≤ s) (hGs : ∀ i, G i * s ≤ L i)
    (c : Fin p → GridPt G) (f : (Fin p → Box3 L) → ℝ) (k : Fin p)
    (shiftOf : (Fin p → Box3 L) → Fin p → Box3 L)
    (dom : Finset (Σ _ : Fin p → Box3 L, Fin p → Box3 L))
    (hdom_mem : ∀ q ∈ dom, q.1 ∈ (Fintype.piFinset fun j => coarseCube s hGs (c j)) ∧
      q.2 ∈ (Fintype.piFinset fun j => coarseCube s hGs (c j)))
    (hsh_cube : ∀ q ∈ dom, ∀ i : Fin 3, (c k i).val * s ≤ (shiftOf q.1 k i).val ∧ (shiftOf q.1 k i).val < ((c k i).val + 1) * s)
    (hsh_dist : ∀ q ∈ dom, natDist (shiftOf q.1 k 1).val (q.1 k 1).val ≤ p ∧ natDist (shiftOf q.1 k 2).val (q.1 k 2).val ≤ p) :
    let Qp : Finset (Fin p → Box3 L) := Fintype.piFinset fun j => coarseCube s hGs (c j)
    (∑ q ∈ dom, ∑ t : Fin (L 1), if (c k 1).val * s ≤ t.val ∧ t.val < ((c k 1).val + 1) * s ∧ natDist t.val (q.1 k 1).val ≤ p
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (q.1 k) 1 t)) k 1 else 0) +
    (∑ q ∈ dom, ∑ t : Fin (L 2), if (c k 2).val * s ≤ t.val ∧ t.val < ((c k 2).val + 1) * s ∧ natDist t.val (q.1 k 2).val ≤ p
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (setCoord (q.1 k) 1 (shiftOf q.1 k 1).val (shiftOf q.1 k 1).isLt) 2 t)) k 2 else 0) +
    (∑ q ∈ dom, ∑ t : Fin (L 0), if (c k 0).val * s ≤ t.val ∧ t.val < ((c k 0).val + 1) * s
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (shiftOf q.1 k) 0 t)) k 0 else 0) +
    (∑ q ∈ dom, ∑ t : Fin (L 1), if (c k 1).val * s ≤ t.val ∧ t.val < ((c k 1).val + 1) * s
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (setCoord (shiftOf q.1 k) 0 (q.2 k 0).val (q.2 k 0).isLt) 1 t)) k 1 else 0) +
    (∑ q ∈ dom, ∑ t : Fin (L 2), if (c k 2).val * s ≤ t.val ∧ t.val < ((c k 2).val + 1) * s
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (q.2 k) 2 t)) k 2 else 0) ≤
    20 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) * ∑ d : Fin 3, ∑ w ∈ Qp, edgeDiffSq f w k d := by
  intro Qp
  have hs_pos : 0 < s := by nlinarith
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hQ_bd : ∀ i : Fin 3, ((c k i).val + 1) * s ≤ L i := fun i =>
    (Nat.mul_le_mul_right s (c k i).isLt).trans (hGs i)
  let freeOther := Fintype.piFinset fun m : {m : Fin p // m ≠ k} => coarseCube s hGs (c m.1)
  have hfree_card : freeOther.card = s ^ (3 * (p - 1)) := by
    rw [Fintype.card_piFinset]; simp_rw [coarseCube_card s hGs]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, ← pow_mul]
  have hother_of : ∀ (q : Σ _ : Fin p → Box3 L, Fin p → Box3 L), q ∈ dom →
      (fun m : {m : Fin p // m ≠ k} => if m.1.val < k.val then q.1 m.1 else q.2 m.1) ∈ freeOther := fun ⟨x, z⟩ hq => by
    have ⟨hxQ, hzQ⟩ := hdom_mem ⟨x, z⟩ hq
    exact Fintype.mem_piFinset.mpr fun m => by split_ifs <;> [exact Fintype.mem_piFinset.mp hxQ m.1; exact Fintype.mem_piFinset.mp hzQ m.1]
  let Q1 (i : Fin 3) : Finset (Fin (L i)) := (Finset.univ : Finset (Fin (L i))).filter fun t =>
    (c k i).val * s ≤ t.val ∧ t.val < ((c k i).val + 1) * s
  let B1 (i : Fin 3) (a : Fin (L i)) : Finset (Fin (L i)) := (Finset.univ : Finset (Fin (L i))).filter fun t =>
    natDist t.val a.val ≤ p
  have hB1_card : ∀ i a, (B1 i a).card ≤ 2 * p + 1 := fun i a => card_fin_within (L i) a.val p
  have hQ1_card : ∀ i, (Q1 i).card = s := fun i =>
    (Finset.card_bij (t := Finset.Ico ((c k i).val * s) (((c k i).val + 1) * s)) (fun t _ => t.val)
      (fun t ht => Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun v hv => ⟨(⟨v, lt_of_lt_of_le (Finset.mem_Ico.mp hv).2 (hQ_bd i)⟩ : Fin (L i)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hv⟩, rfl⟩)).trans (by rw [Nat.card_Ico]; simp [Nat.add_mul])
  have hpow_eq : s ^ (3 * (p - 1)) * s ^ 3 = s ^ (3 * p) := by rw [← pow_add]; congr 1; omega
  have hpow_eq1 : s ^ (3 * (p - 1)) * s ^ 4 = s ^ (3 * p + 1) := by rw [← pow_add]; congr 1; omega
  have hseg_1 : (∑ q ∈ dom, ∑ t : Fin (L 1), if (c k 1).val * s ≤ t.val ∧ t.val < ((c k 1).val + 1) * s ∧ natDist t.val (q.1 k 1).val ≤ p
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (q.1 k) 1 t)) k 1 else 0) ≤
      (((2 * p + 1) * s ^ (3 * p) : ℕ) : ℝ) * ∑ w ∈ Qp, edgeDiffSq f w k 1 := by
    convert poincare_seg_sum_le hGs c f k dom hdom_mem 1
      (fun q t => (c k 1).val * s ≤ t.val ∧ t.val < ((c k 1).val + 1) * s ∧ natDist t.val (q.1 k 1).val ≤ p)
      (fun q t => Function.update (q.1 k) 1 t) ((2 * p + 1) * s ^ (3 * p))
      (fun q hq t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        by_cases hi : i = 1
        · subst hi; simp; exact ⟨ht.1, ht.2.1⟩
        · simp [Function.update_of_ne hi]; exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).1 k)).2 i⟩)
      (fun w _ => by
        let F := (dom.sigma fun _ => (Finset.univ : Finset (Fin (L 1)))).filter
          fun qt => ((c k 1).val * s ≤ qt.2.val ∧ qt.2.val < ((c k 1).val + 1) * s ∧ natDist qt.2.val (qt.1.1 k 1).val ≤ p) ∧
            Function.update (mixConf qt.1.1 qt.1.2 k.val) k (Function.update (qt.1.1 k) 1 qt.2) = w
        let emb := fun qt : Σ _ : Σ _ : Fin p → Box3 L, Fin p → Box3 L, Fin (L 1) =>
          ((fun m : {m : Fin p // m ≠ k} => if m.1.val < k.val then qt.1.1 m.1 else qt.1.2 m.1), (qt.1.1 k 1, qt.1.2 k))
        have hinj : Set.InjOn emb ↑F := by
          rintro ⟨q₁, t₁⟩ h1 ⟨q₂, t₂⟩ h2 heq
          have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
          have hxk : q₁.1 k = q₂.1 k := funext fun i => by
            by_cases hi : i = 1
            · subst hi; exact congr_arg Prod.fst (congr_arg Prod.snd heq)
            · have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) i; simpa [Function.update_of_ne hi] using this
          have hq_eq : q₁ = q₂ := poincare_recon k w q₁ q₂
            (fun m hm => by have := congr_fun hf1.2 m; simpa [Function.update_of_ne hm] using this)
            (fun m hm => by have := congr_fun hf2.2 m; simpa [Function.update_of_ne hm] using this)
            (congr_arg Prod.fst heq) hxk (congr_arg Prod.snd (congr_arg Prod.snd heq))
          subst hq_eq
          have ht_eq : t₁ = t₂ := by have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) 1; simpa using this
          subst ht_eq; rfl
        have hsub : F.image emb ⊆ freeOther ×ˢ (B1 1 (w k 1) ×ˢ coarseCube s hGs (c k)) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨q, t⟩, hqt, rfl⟩
          have hq := (Finset.mem_sigma.mp (Finset.mem_filter.mp hqt).1).1
          have hf := (Finset.mem_filter.mp hqt).2
          have hwk1 : w k 1 = t := by have := congr_fun (congr_fun hf.2 k) 1; simpa using this.symm
          exact Finset.mem_product.mpr ⟨hother_of q hq, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwk1, natDist_symm]; exact hf.1.2.2⟩,
             Fintype.mem_piFinset.mp (hdom_mem q hq).2 k⟩⟩
        have hF_bd : F.card ≤ (2 * p + 1) * s ^ (3 * p) :=
          calc F.card = (F.image emb).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (freeOther ×ˢ (B1 1 (w k 1) ×ˢ coarseCube s hGs (c k))).card := Finset.card_le_card hsub
            _ = freeOther.card * ((B1 1 (w k 1)).card * (coarseCube s hGs (c k)).card) := by simp [Finset.card_product]
            _ ≤ s ^ (3 * (p - 1)) * ((2 * p + 1) * s ^ 3) := by
                rw [hfree_card, coarseCube_card s hGs]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hB1_card 1 _))
            _ = (2 * p + 1) * (s ^ (3 * (p - 1)) * s ^ 3) := by ring
            _ = (2 * p + 1) * s ^ (3 * p) := by rw [hpow_eq]
        convert hF_bd)
  have hseg_2 : (∑ q ∈ dom, ∑ t : Fin (L 2), if (c k 2).val * s ≤ t.val ∧ t.val < ((c k 2).val + 1) * s ∧ natDist t.val (q.1 k 2).val ≤ p
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (setCoord (q.1 k) 1 (shiftOf q.1 k 1).val (shiftOf q.1 k 1).isLt) 2 t)) k 2 else 0) ≤
      (((2 * p + 1) ^ 2 * s ^ (3 * p) : ℕ) : ℝ) * ∑ w ∈ Qp, edgeDiffSq f w k 2 := by
    convert poincare_seg_sum_le hGs c f k dom hdom_mem 2
      (fun q t => (c k 2).val * s ≤ t.val ∧ t.val < ((c k 2).val + 1) * s ∧ natDist t.val (q.1 k 2).val ≤ p)
      (fun q t => Function.update (setCoord (q.1 k) 1 (shiftOf q.1 k 1).val (shiftOf q.1 k 1).isLt) 2 t) ((2 * p + 1) ^ 2 * s ^ (3 * p))
      (fun q hq t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        fin_cases i
        · simp [setCoord]; exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).1 k)).2 0
        · simp [setCoord]; exact hsh_cube q hq 1
        · simp; exact ⟨ht.1, ht.2.1⟩⟩)
      (fun w _ => by
        let F := (dom.sigma fun _ => (Finset.univ : Finset (Fin (L 2)))).filter
          fun qt => ((c k 2).val * s ≤ qt.2.val ∧ qt.2.val < ((c k 2).val + 1) * s ∧ natDist qt.2.val (qt.1.1 k 2).val ≤ p) ∧
            Function.update (mixConf qt.1.1 qt.1.2 k.val) k (Function.update (setCoord (qt.1.1 k) 1 (shiftOf qt.1.1 k 1).val (shiftOf qt.1.1 k 1).isLt) 2 qt.2) = w
        let emb := fun qt : Σ _ : Σ _ : Fin p → Box3 L, Fin p → Box3 L, Fin (L 2) =>
          ((fun m : {m : Fin p // m ≠ k} => if m.1.val < k.val then qt.1.1 m.1 else qt.1.2 m.1), ((qt.1.1 k 1, qt.1.1 k 2), qt.1.2 k))
        have hinj : Set.InjOn emb ↑F := by
          rintro ⟨q₁, t₁⟩ h1 ⟨q₂, t₂⟩ h2 heq
          have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
          have hxk : q₁.1 k = q₂.1 k := funext fun i => by
            fin_cases i
            · have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) 0; simpa [setCoord] using this
            · exact congr_arg Prod.fst (congr_arg Prod.fst (congr_arg Prod.snd heq))
            · exact congr_arg Prod.snd (congr_arg Prod.fst (congr_arg Prod.snd heq))
          have hq_eq : q₁ = q₂ := poincare_recon k w q₁ q₂
            (fun m hm => by have := congr_fun hf1.2 m; simpa [Function.update_of_ne hm] using this)
            (fun m hm => by have := congr_fun hf2.2 m; simpa [Function.update_of_ne hm] using this)
            (congr_arg Prod.fst heq) hxk (congr_arg Prod.snd (congr_arg Prod.snd heq))
          subst hq_eq
          have ht_eq : t₁ = t₂ := by have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) 2; simpa using this
          subst ht_eq; rfl
        have hsub : F.image emb ⊆ freeOther ×ˢ ((B1 1 (w k 1) ×ˢ B1 2 (w k 2)) ×ˢ coarseCube s hGs (c k)) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨q, t⟩, hqt, rfl⟩
          have hq := (Finset.mem_sigma.mp (Finset.mem_filter.mp hqt).1).1
          have hf := (Finset.mem_filter.mp hqt).2
          have hwk1 : w k 1 = shiftOf q.1 k 1 := by
            have := congr_fun (congr_fun hf.2 k) 1; simpa [setCoord] using this.symm
          have hwk2 : w k 2 = t := by have := congr_fun (congr_fun hf.2 k) 2; simpa using this.symm
          exact Finset.mem_product.mpr ⟨hother_of q hq, Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwk1, natDist_symm]; exact (hsh_dist q hq).1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwk2, natDist_symm]; exact hf.1.2.2⟩⟩,
             Fintype.mem_piFinset.mp (hdom_mem q hq).2 k⟩⟩
        have hF_bd : F.card ≤ (2 * p + 1) ^ 2 * s ^ (3 * p) :=
          calc F.card = (F.image emb).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
            _ = freeOther.card * (((B1 1 (w k 1)).card * (B1 2 (w k 2)).card) * (coarseCube s hGs (c k)).card) := by simp [Finset.card_product]
            _ ≤ s ^ (3 * (p - 1)) * (((2 * p + 1) * (2 * p + 1)) * s ^ 3) := by
                rw [hfree_card, coarseCube_card s hGs]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hB1_card 1 _) (hB1_card 2 _)))
            _ = (2 * p + 1) ^ 2 * (s ^ (3 * (p - 1)) * s ^ 3) := by ring
            _ = (2 * p + 1) ^ 2 * s ^ (3 * p) := by rw [hpow_eq]
        convert hF_bd)
  have hseg_3 : (∑ q ∈ dom, ∑ t : Fin (L 0), if (c k 0).val * s ≤ t.val ∧ t.val < ((c k 0).val + 1) * s
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (shiftOf q.1 k) 0 t)) k 0 else 0) ≤
      (((2 * p + 1) ^ 2 * s ^ (3 * p + 1) : ℕ) : ℝ) * ∑ w ∈ Qp, edgeDiffSq f w k 0 := by
    convert poincare_seg_sum_le hGs c f k dom hdom_mem 0
      (fun _ t => (c k 0).val * s ≤ t.val ∧ t.val < ((c k 0).val + 1) * s)
      (fun q t => Function.update (shiftOf q.1 k) 0 t) ((2 * p + 1) ^ 2 * s ^ (3 * p + 1))
      (fun q hq t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        by_cases hi : i = 0
        · subst hi; simp; exact ht
        · simp [Function.update_of_ne hi]; exact hsh_cube q hq i⟩)
      (fun w _ => by
        let F := (dom.sigma fun _ => (Finset.univ : Finset (Fin (L 0)))).filter
          fun qt => ((c k 0).val * s ≤ qt.2.val ∧ qt.2.val < ((c k 0).val + 1) * s) ∧
            Function.update (mixConf qt.1.1 qt.1.2 k.val) k (Function.update (shiftOf qt.1.1 k) 0 qt.2) = w
        let emb := fun qt : Σ _ : Σ _ : Fin p → Box3 L, Fin p → Box3 L, Fin (L 0) =>
          ((fun m : {m : Fin p // m ≠ k} => if m.1.val < k.val then qt.1.1 m.1 else qt.1.2 m.1), ((qt.1.1 k 0, (qt.1.1 k 1, qt.1.1 k 2)), qt.1.2 k))
        have hinj : Set.InjOn emb ↑F := by
          rintro ⟨q₁, t₁⟩ h1 ⟨q₂, t₂⟩ h2 heq
          have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
          have h10 : q₁.1 k 0 = q₂.1 k 0 := congr_arg Prod.fst (congr_arg Prod.fst (congr_arg Prod.snd heq))
          have h11 : q₁.1 k 1 = q₂.1 k 1 := congr_arg Prod.fst (congr_arg Prod.snd (congr_arg Prod.fst (congr_arg Prod.snd heq)))
          have h12 : q₁.1 k 2 = q₂.1 k 2 := congr_arg Prod.snd (congr_arg Prod.snd (congr_arg Prod.fst (congr_arg Prod.snd heq)))
          have hxk : q₁.1 k = q₂.1 k := funext fun i => by fin_cases i <;> assumption
          have hq_eq : q₁ = q₂ := poincare_recon k w q₁ q₂
            (fun m hm => by have := congr_fun hf1.2 m; simpa [Function.update_of_ne hm] using this)
            (fun m hm => by have := congr_fun hf2.2 m; simpa [Function.update_of_ne hm] using this)
            (congr_arg Prod.fst heq) hxk (congr_arg Prod.snd (congr_arg Prod.snd heq))
          subst hq_eq
          have ht_eq : t₁ = t₂ := by have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) 0; simpa using this
          subst ht_eq; rfl
        have hsub : F.image emb ⊆ freeOther ×ˢ ((Q1 0 ×ˢ (B1 1 (w k 1) ×ˢ B1 2 (w k 2))) ×ˢ coarseCube s hGs (c k)) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨q, t⟩, hqt, rfl⟩
          have hq := (Finset.mem_sigma.mp (Finset.mem_filter.mp hqt).1).1
          have hf := (Finset.mem_filter.mp hqt).2
          have hwk1 : w k 1 = shiftOf q.1 k 1 := by have := congr_fun (congr_fun hf.2 k) 1; simpa using this.symm
          have hwk2 : w k 2 = shiftOf q.1 k 2 := by have := congr_fun (congr_fun hf.2 k) 2; simpa using this.symm
          exact Finset.mem_product.mpr ⟨hother_of q hq, Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).1 k)).2 0⟩,
               Finset.mem_product.mpr
                 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwk1, natDist_symm]; exact (hsh_dist q hq).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwk2, natDist_symm]; exact (hsh_dist q hq).2⟩⟩⟩,
             Fintype.mem_piFinset.mp (hdom_mem q hq).2 k⟩⟩
        have hF_bd : F.card ≤ (2 * p + 1) ^ 2 * s ^ (3 * p + 1) :=
          calc F.card = (F.image emb).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
            _ = freeOther.card * (((Q1 0).card * ((B1 1 (w k 1)).card * (B1 2 (w k 2)).card)) * (coarseCube s hGs (c k)).card) := by simp [Finset.card_product]
            _ ≤ s ^ (3 * (p - 1)) * ((s * ((2 * p + 1) * (2 * p + 1))) * s ^ 3) := by
                rw [hfree_card, hQ1_card 0, coarseCube_card s hGs]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hB1_card 1 _) (hB1_card 2 _))))
            _ = (2 * p + 1) ^ 2 * (s ^ (3 * (p - 1)) * s ^ 4) := by ring
            _ = (2 * p + 1) ^ 2 * s ^ (3 * p + 1) := by rw [hpow_eq1]
        convert hF_bd)
  have hseg_4 : (∑ q ∈ dom, ∑ t : Fin (L 1), if (c k 1).val * s ≤ t.val ∧ t.val < ((c k 1).val + 1) * s
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (setCoord (shiftOf q.1 k) 0 (q.2 k 0).val (q.2 k 0).isLt) 1 t)) k 1 else 0) ≤
      (((2 * p + 1) * s ^ (3 * p + 1) : ℕ) : ℝ) * ∑ w ∈ Qp, edgeDiffSq f w k 1 := by
    convert poincare_seg_sum_le hGs c f k dom hdom_mem 1
      (fun _ t => (c k 1).val * s ≤ t.val ∧ t.val < ((c k 1).val + 1) * s)
      (fun q t => Function.update (setCoord (shiftOf q.1 k) 0 (q.2 k 0).val (q.2 k 0).isLt) 1 t) ((2 * p + 1) * s ^ (3 * p + 1))
      (fun q hq t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        fin_cases i
        · simp [setCoord]; exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).2 k)).2 0
        · simp; exact ht
        · simp [setCoord]; exact hsh_cube q hq 2⟩)
      (fun w _ => by
        let F := (dom.sigma fun _ => (Finset.univ : Finset (Fin (L 1)))).filter
          fun qt => ((c k 1).val * s ≤ qt.2.val ∧ qt.2.val < ((c k 1).val + 1) * s) ∧
            Function.update (mixConf qt.1.1 qt.1.2 k.val) k (Function.update (setCoord (shiftOf qt.1.1 k) 0 (qt.1.2 k 0).val (qt.1.2 k 0).isLt) 1 qt.2) = w
        let emb := fun qt : Σ _ : Σ _ : Fin p → Box3 L, Fin p → Box3 L, Fin (L 1) =>
          ((fun m : {m : Fin p // m ≠ k} => if m.1.val < k.val then qt.1.1 m.1 else qt.1.2 m.1), ((qt.1.1 k 0, (qt.1.1 k 1, qt.1.1 k 2)), (qt.1.2 k 1, qt.1.2 k 2)))
        have hinj : Set.InjOn emb ↑F := by
          rintro ⟨q₁, t₁⟩ h1 ⟨q₂, t₂⟩ h2 heq
          have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
          have h10 : q₁.1 k 0 = q₂.1 k 0 := congr_arg Prod.fst (congr_arg Prod.fst (congr_arg Prod.snd heq))
          have h11 : q₁.1 k 1 = q₂.1 k 1 := congr_arg Prod.fst (congr_arg Prod.snd (congr_arg Prod.fst (congr_arg Prod.snd heq)))
          have h12 : q₁.1 k 2 = q₂.1 k 2 := congr_arg Prod.snd (congr_arg Prod.snd (congr_arg Prod.fst (congr_arg Prod.snd heq)))
          have h21 : q₁.2 k 1 = q₂.2 k 1 := congr_arg Prod.fst (congr_arg Prod.snd (congr_arg Prod.snd heq))
          have h22 : q₁.2 k 2 = q₂.2 k 2 := congr_arg Prod.snd (congr_arg Prod.snd (congr_arg Prod.snd heq))
          have hxk : q₁.1 k = q₂.1 k := funext fun i => by fin_cases i <;> assumption
          have hzk : q₁.2 k = q₂.2 k := funext fun i => by
            fin_cases i
            · have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) 0; simpa [setCoord] using this
            · exact h21
            · exact h22
          have hq_eq : q₁ = q₂ := poincare_recon k w q₁ q₂
            (fun m hm => by have := congr_fun hf1.2 m; simpa [Function.update_of_ne hm] using this)
            (fun m hm => by have := congr_fun hf2.2 m; simpa [Function.update_of_ne hm] using this)
            (congr_arg Prod.fst heq) hxk hzk
          subst hq_eq
          have ht_eq : t₁ = t₂ := by have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) 1; simpa using this
          subst ht_eq; rfl
        have hsub : F.image emb ⊆ freeOther ×ˢ ((Q1 0 ×ˢ (Q1 1 ×ˢ B1 2 (w k 2))) ×ˢ (Q1 1 ×ˢ Q1 2)) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨q, t⟩, hqt, rfl⟩
          have hq := (Finset.mem_sigma.mp (Finset.mem_filter.mp hqt).1).1
          have hf := (Finset.mem_filter.mp hqt).2
          have hwk2 : w k 2 = shiftOf q.1 k 2 := by have := congr_fun (congr_fun hf.2 k) 2; simpa [setCoord] using this.symm
          exact Finset.mem_product.mpr ⟨hother_of q hq, Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).1 k)).2 0⟩,
               Finset.mem_product.mpr
                 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).1 k)).2 1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwk2, natDist_symm]; exact (hsh_dist q hq).2⟩⟩⟩,
             Finset.mem_product.mpr
               ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).2 k)).2 1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).2 k)).2 2⟩⟩⟩⟩
        have hF_bd : F.card ≤ (2 * p + 1) * s ^ (3 * p + 1) :=
          calc F.card = (F.image emb).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
            _ = freeOther.card * (((Q1 0).card * ((Q1 1).card * (B1 2 (w k 2)).card)) * ((Q1 1).card * (Q1 2).card)) := by simp [Finset.card_product]
            _ ≤ s ^ (3 * (p - 1)) * ((s * (s * (2 * p + 1))) * (s * s)) := by
                rw [hfree_card, hQ1_card 0, hQ1_card 1, hQ1_card 2]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hB1_card 2 _))))
            _ = (2 * p + 1) * (s ^ (3 * (p - 1)) * s ^ 4) := by ring
            _ = (2 * p + 1) * s ^ (3 * p + 1) := by rw [hpow_eq1]
        convert hF_bd)
  have hseg_5 : (∑ q ∈ dom, ∑ t : Fin (L 2), if (c k 2).val * s ≤ t.val ∧ t.val < ((c k 2).val + 1) * s
      then edgeDiffSq f (Function.update (mixConf q.1 q.2 k.val) k (Function.update (q.2 k) 2 t)) k 2 else 0) ≤
      ((s ^ (3 * p + 1) : ℕ) : ℝ) * ∑ w ∈ Qp, edgeDiffSq f w k 2 := by
    convert poincare_seg_sum_le hGs c f k dom hdom_mem 2
      (fun _ t => (c k 2).val * s ≤ t.val ∧ t.val < ((c k 2).val + 1) * s)
      (fun q t => Function.update (q.2 k) 2 t) (s ^ (3 * p + 1))
      (fun q hq t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        by_cases hi : i = 2
        · subst hi; simp; exact ht
        · simp [Function.update_of_ne hi]; exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).2 k)).2 i⟩)
      (fun w _ => by
        let F := (dom.sigma fun _ => (Finset.univ : Finset (Fin (L 2)))).filter
          fun qt => ((c k 2).val * s ≤ qt.2.val ∧ qt.2.val < ((c k 2).val + 1) * s) ∧
            Function.update (mixConf qt.1.1 qt.1.2 k.val) k (Function.update (qt.1.2 k) 2 qt.2) = w
        let emb := fun qt : Σ _ : Σ _ : Fin p → Box3 L, Fin p → Box3 L, Fin (L 2) =>
          ((fun m : {m : Fin p // m ≠ k} => if m.1.val < k.val then qt.1.1 m.1 else qt.1.2 m.1), (qt.1.1 k, qt.1.2 k 2))
        have hinj : Set.InjOn emb ↑F := by
          rintro ⟨q₁, t₁⟩ h1 ⟨q₂, t₂⟩ h2 heq
          have hf1 := (Finset.mem_filter.mp h1).2; have hf2 := (Finset.mem_filter.mp h2).2
          have hzk : q₁.2 k = q₂.2 k := funext fun i => by
            by_cases hi : i = 2
            · subst hi; exact congr_arg Prod.snd (congr_arg Prod.snd heq)
            · have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) i; simpa [Function.update_of_ne hi] using this
          have hq_eq : q₁ = q₂ := poincare_recon k w q₁ q₂
            (fun m hm => by have := congr_fun hf1.2 m; simpa [Function.update_of_ne hm] using this)
            (fun m hm => by have := congr_fun hf2.2 m; simpa [Function.update_of_ne hm] using this)
            (congr_arg Prod.fst heq) (congr_arg Prod.fst (congr_arg Prod.snd heq)) hzk
          subst hq_eq
          have ht_eq : t₁ = t₂ := by have := congr_fun (congr_fun (hf1.2.trans hf2.2.symm) k) 2; simpa using this
          subst ht_eq; rfl
        have hsub : F.image emb ⊆ freeOther ×ˢ (coarseCube s hGs (c k) ×ˢ Q1 2) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨q, t⟩, hqt, rfl⟩
          have hq := (Finset.mem_sigma.mp (Finset.mem_filter.mp hqt).1).1
          exact Finset.mem_product.mpr ⟨hother_of q hq, Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp (hdom_mem q hq).1 k,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (hdom_mem q hq).2 k)).2 2⟩⟩⟩
        have hF_bd : F.card ≤ s ^ (3 * p + 1) :=
          calc F.card = (F.image emb).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
            _ = freeOther.card * ((coarseCube s hGs (c k)).card * (Q1 2).card) := by simp [Finset.card_product]
            _ = s ^ (3 * (p - 1)) * (s ^ 3 * s) := by rw [hfree_card, coarseCube_card s hGs, hQ1_card 2]
            _ = s ^ (3 * (p - 1)) * s ^ 4 := by ring
            _ = s ^ (3 * p + 1) := hpow_eq1
        convert hF_bd)
  have he_nn : ∀ d : Fin 3, 0 ≤ ∑ w ∈ Qp, edgeDiffSq f w k d := fun d =>
    Finset.sum_nonneg fun _ _ => edgeDiffSq_nonneg _ _ _ _
  have hs_le : (s : ℝ) ^ (3 * p) ≤ (s : ℝ) ^ (3 * p + 1) := by
    rw [pow_succ]; nlinarith [show (1 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs_pos, pow_nonneg hs_r_pos.le (3 * p)]
  have hC_nn : 0 ≤ (s : ℝ) ^ (3 * p + 1) := pow_nonneg hs_r_pos.le (3 * p + 1)
  have hc1_le : (((2 * p + 1) * s ^ (3 * p) : ℕ) : ℝ) ≤ 4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) := by
    push_cast; exact mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) hs_le (by positivity) (by positivity)
  have hc2_le : (((2 * p + 1) ^ 2 * s ^ (3 * p) : ℕ) : ℝ) ≤ 4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) := by
    push_cast; exact mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) hs_le (by positivity) (by positivity)
  have hc3_le : (((2 * p + 1) ^ 2 * s ^ (3 * p + 1) : ℕ) : ℝ) ≤ 4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) := by
    push_cast; exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) hC_nn
  have hc4_le : (((2 * p + 1) * s ^ (3 * p + 1) : ℕ) : ℝ) ≤ 4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) := by
    push_cast; exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) hC_nn
  have hc5_le : ((s ^ (3 * p + 1) : ℕ) : ℝ) ≤ 4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) := by
    push_cast
    exact (one_mul ((s : ℝ) ^ (3 * p + 1))).symm.le.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) hC_nn)
  rw [Fin.sum_univ_three]
  calc _ ≤ (4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1)) * ∑ w ∈ Qp, edgeDiffSq f w k 1 +
           (4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1)) * ∑ w ∈ Qp, edgeDiffSq f w k 2 +
           (4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1)) * ∑ w ∈ Qp, edgeDiffSq f w k 0 +
           (4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1)) * ∑ w ∈ Qp, edgeDiffSq f w k 1 +
           (4 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1)) * ∑ w ∈ Qp, edgeDiffSq f w k 2 := add_le_add (add_le_add (add_le_add (add_le_add
            (hseg_1.trans (mul_le_mul_of_nonneg_right hc1_le (he_nn 1)))
            (hseg_2.trans (mul_le_mul_of_nonneg_right hc2_le (he_nn 2))))
            (hseg_3.trans (mul_le_mul_of_nonneg_right hc3_le (he_nn 0))))
            (hseg_4.trans (mul_le_mul_of_nonneg_right hc4_le (he_nn 1))))
            (hseg_5.trans (mul_le_mul_of_nonneg_right hc5_le (he_nn 2)))
    _ ≤ 20 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) *
          (∑ w ∈ Qp, edgeDiffSq f w k 0 + ∑ w ∈ Qp, edgeDiffSq f w k 1 + ∑ w ∈ Qp, edgeDiffSq f w k 2) := by
          have hC : 0 ≤ ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) := by positivity
          nlinarith [he_nn 0, he_nn 1, he_nn 2, hC]

/-- 5-segment collision-free `p`-particle Poincaré inequality on `GoodCubeConf s p c`:
`∑_{x, y ∈ Good} (f x - f y)^2 ≤ 1600 * p * (p + 1)^2 * s^{3p + 2} * rawEnergyOn f (∏ k, Q(c k, s))`! -/
theorem cube_poincare_le {L : Fin 3 → ℕ} {G : Fin 3 → ℕ} {s p : ℕ}
    (hp : 1 ≤ p) (hs : 20 * p * p ≤ s) (hGs : ∀ i, G i * s ≤ L i)
    (c : Fin p → GridPt G) (f : (Fin p → Box3 L) → ℝ) :
    let Qp : Finset (Fin p → Box3 L) := Fintype.piFinset fun k => coarseCube s hGs (c k)
    let Good : Finset (Fin p → Box3 L) := Finset.univ.filter (GoodCubeConf s p c)
    ∑ x ∈ Good, ∑ y ∈ Good, (f x - f y) ^ 2 ≤
      1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 2) * rawEnergyOn f Qp := by
  intro Qp Good
  have hs_pos : 0 < s := by nlinarith
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hQ_bd : ∀ (k : Fin p) (i : Fin 3), ((c k i).val + 1) * s ≤ L i := fun k i =>
    (Nat.mul_le_mul_right s (c k i).isLt).trans (hGs i)
  have hQ_card : Qp.card = s ^ (3 * p) := by
    rw [Fintype.card_piFinset]; simp_rw [coarseCube_card s hGs]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hGood_sub : Good ⊆ Qp := fun x hx =>
    Fintype.mem_piFinset.mpr fun k => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1 k⟩
  -- Deterministic shifted intermediate `x'` avoiding all `x j` on axes 1 and 2
  have hshift_ex : ∀ x ∈ Good, ∃ x' : Fin p → Box3 L,
      (∀ k : Fin p, x' k 0 = x k 0) ∧
      (∀ k : Fin p, ∀ i : Fin 3, (c k i).val * s ≤ (x' k i).val ∧ (x' k i).val < ((c k i).val + 1) * s) ∧
      (∀ k : Fin p, natDist (x' k 1).val (x k 1).val ≤ p ∧ natDist (x' k 2).val (x k 2).val ≤ p) ∧
      (∀ k j : Fin p, j ≠ k → (x' k 1).val ≠ (x j 1).val ∧ (x' k 2).val ≠ (x j 2).val) := by
    intro x hx; have hG := (Finset.mem_filter.mp hx).2
    have h1 : ∀ k : Fin p, ∃ v : ℕ, (c k 1).val * s ≤ v ∧ v < ((c k 1).val + 1) * s ∧
        natDist v (x k 1).val ≤ p ∧ v ∉ (Finset.univ.erase k).image (fun j => (x j 1).val) := fun k => by
      have hhi : (x k 1).val < (c k 1).val * s + s := by have := (hG.1 k 1).2; rwa [Nat.add_mul, one_mul] at this
      obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_clean_shift (p := p) (hG.1 k 1).1 hhi (by nlinarith)
        ((Finset.univ.erase k).image (fun j => (x j 1).val))
        (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega))
      exact ⟨v, hv1, by rw [Nat.add_mul, one_mul]; exact hv2, hv3, hv4⟩
    have h2 : ∀ k : Fin p, ∃ v : ℕ, (c k 2).val * s ≤ v ∧ v < ((c k 2).val + 1) * s ∧
        natDist v (x k 2).val ≤ p ∧ v ∉ (Finset.univ.erase k).image (fun j => (x j 2).val) := fun k => by
      have hhi : (x k 2).val < (c k 2).val * s + s := by have := (hG.1 k 2).2; rwa [Nat.add_mul, one_mul] at this
      obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_clean_shift (p := p) (hG.1 k 2).1 hhi (by nlinarith)
        ((Finset.univ.erase k).image (fun j => (x j 2).val))
        (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega))
      exact ⟨v, hv1, by rw [Nat.add_mul, one_mul]; exact hv2, hv3, hv4⟩
    choose v1 hv1 using h1; choose v2 hv2 using h2
    refine ⟨fun k => setCoord (setCoord (x k) 1 (v1 k) (lt_of_lt_of_le (hv1 k).2.1 (hQ_bd k 1)))
        2 (v2 k) (lt_of_lt_of_le (hv2 k).2.1 (hQ_bd k 2)),
      fun k => by simp [setCoord],
      fun k i => by
        fin_cases i
        · simp [setCoord]; exact hG.1 k 0
        · simp [setCoord]; exact ⟨(hv1 k).1, (hv1 k).2.1⟩
        · simp [setCoord]; exact ⟨(hv2 k).1, (hv2 k).2.1⟩,
      fun k => ⟨by simp [setCoord]; exact (hv1 k).2.2.1,
                by simp [setCoord]; exact (hv2 k).2.2.1⟩,
      fun k j hjk => ⟨by
        simp [setCoord]
        intro heq; exact (hv1 k).2.2.2 (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, heq.symm⟩),
        by
        simp [setCoord]; intro heq
        exact (hv2 k).2.2.2 (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, heq.symm⟩)⟩⟩
  let shiftOf (x : Fin p → Box3 L) : Fin p → Box3 L :=
    if hx : x ∈ Good then (hshift_ex x hx).choose else x
  -- Define `GoodZ x` and `GoodZ2 x y`
  let GoodZ (x : Fin p → Box3 L) : Finset (Fin p → Box3 L) :=
    Qp.filter fun z =>
      (∀ k j : Fin p, ∀ i : Fin 3, (z k i).val ≠ (x j i).val) ∧
      (∀ k j : Fin p, (z k 1).val ≠ (shiftOf x j 1).val ∧ (z k 2).val ≠ (shiftOf x j 2).val) ∧
      (∀ k₁ k₂ : Fin p, k₁ ≠ k₂ → ∀ i : Fin 3, (z k₁ i).val ≠ (z k₂ i).val)
  let GoodZ2 (x y : Fin p → Box3 L) : Finset (Fin p → Box3 L) := GoodZ x ∩ GoodZ y
  -- Lower bound `|GoodZ2 x y| ≥ s^{3p} / 4` via sequential coordinate counting!
  have hcard_goodZ2 : ∀ x y : Fin p → Box3 L, ((s : ℝ) ^ (3 * p)) / 4 ≤ ((GoodZ2 x y).card : ℝ) :=
    fun x y => goodZ2_card_lb hp hs hGs c shiftOf x y
  -- Step 1: Bound `(f x - f z)^2` for `x ∈ Good` and `z ∈ GoodZ x` via the `p`-particle 5-segment path!
  have hsingle_xz : ∑ x ∈ Good, ∑ z ∈ GoodZ x, (f x - f z) ^ 2 ≤
      100 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 2) * rawEnergyOn f Qp := by
    have hpt_xz : ∀ x ∈ Good, ∀ z ∈ GoodZ x,
        (f x - f z) ^ 2 ≤ (p : ℝ) * ∑ k : Fin p, (f (mixConf x z (k.val + 1)) - f (mixConf x z k.val)) ^ 2 := by
      intro x _ z _
      have htele := path_sq_le (fun m : ℕ => f (mixConf x z m)) (L := p) (fun j => j.val)
      have hm0 : mixConf x z 0 = x := funext fun m => by simp [mixConf]
      have hmp : mixConf x z p = z := funext fun m => by simp [mixConf, m.isLt]
      rw [show (f x - f z) ^ 2 = (f (mixConf x z p) - f (mixConf x z 0)) ^ 2 by rw [hm0, hmp]; ring]
      exact htele
    -- 5-segment bound for moving particle `k` from `x k` to `z k` inside `mixConf x z k.val`
    have hmove_k : ∀ x ∈ Good, ∀ z ∈ GoodZ x, ∀ k : Fin p,
        (f (mixConf x z (k.val + 1)) - f (mixConf x z k.val)) ^ 2 ≤
          5 * (s : ℝ) *
            ((∑ t : Fin (L 1), if (c k 1).val * s ≤ t.val ∧ t.val < ((c k 1).val + 1) * s ∧
                natDist t.val (x k 1).val ≤ p
                then edgeDiffSq f (Function.update (mixConf x z k.val) k (Function.update (x k) 1 t)) k 1 else 0) +
             (∑ t : Fin (L 2), if (c k 2).val * s ≤ t.val ∧ t.val < ((c k 2).val + 1) * s ∧
                natDist t.val (x k 2).val ≤ p
                then edgeDiffSq f (Function.update (mixConf x z k.val) k (Function.update (setCoord (x k) 1 (shiftOf x k 1).val (shiftOf x k 1).isLt) 2 t)) k 2 else 0) +
             (∑ t : Fin (L 0), if (c k 0).val * s ≤ t.val ∧ t.val < ((c k 0).val + 1) * s
                then edgeDiffSq f (Function.update (mixConf x z k.val) k (Function.update (shiftOf x k) 0 t)) k 0 else 0) +
             (∑ t : Fin (L 1), if (c k 1).val * s ≤ t.val ∧ t.val < ((c k 1).val + 1) * s
                then edgeDiffSq f (Function.update (mixConf x z k.val) k (Function.update (setCoord (shiftOf x k) 0 (z k 0).val (z k 0).isLt) 1 t)) k 1 else 0) +
             (∑ t : Fin (L 2), if (c k 2).val * s ≤ t.val ∧ t.val < ((c k 2).val + 1) * s
                then edgeDiffSq f (Function.update (mixConf x z k.val) k (Function.update (z k) 2 t)) k 2 else 0)) := by
      intro x hx z hz k
      have hG := (Finset.mem_filter.mp hx).2
      have hz' := Finset.mem_filter.mp hz
      have hsh : shiftOf x = (hshift_ex x hx).choose := dite_eq_left hx
      have hsp := (hshift_ex x hx).choose_spec
      rw [← hsh] at hsp
      set wk := mixConf x z k.val
      have hwk_k : wk k = x k := by simp [wk, mixConf]
      have hother : ∀ j₁ j₂, j₁ ≠ k → j₂ ≠ k → wk j₁ = wk j₂ → j₁ = j₂ := by
        intro j₁ j₂ h1 h2 heq; dsimp only [wk, mixConf] at heq
        split_ifs at heq with hj1 hj2
        · by_contra hne; exact hz'.2.2.2 j₁ j₂ hne 0 (congr_arg Fin.val (congr_fun heq 0))
        · exfalso; exact hz'.2.1 j₁ j₂ 0 (congr_arg Fin.val (congr_fun heq 0))
        · exfalso; exact hz'.2.1 j₂ j₁ 0 (congr_arg Fin.val (congr_fun heq.symm 0))
        · exact goodCubeConf_injective hG heq
      -- 5 waypoints: `u0 = x k`, `u1`, `u2 = shiftOf x k`, `u3`, `u4`, `u5 = z k`
      let u1 : Box3 L := setCoord (x k) 1 (shiftOf x k 1).val (shiftOf x k 1).isLt
      let u2 : Box3 L := shiftOf x k
      have hu2_eq : setCoord u1 2 (shiftOf x k 2).val (shiftOf x k 2).isLt = u2 := by
        funext i; fin_cases i
        · simp [u1, u2, setCoord, hsp.1 k]
        · simp [u1, u2, setCoord]
        · simp [u2, setCoord]
      let u3 : Box3 L := setCoord u2 0 (z k 0).val (z k 0).isLt
      let u4 : Box3 L := setCoord u3 1 (z k 1).val (z k 1).isLt
      have hu5_eq : setCoord u4 2 (z k 2).val (z k 2).isLt = z k := by
        funext i; fin_cases i <;> simp [u4, u3, setCoord]
      have hupd_0 : Function.update wk k (x k) = wk := by rw [← hwk_k, Function.update_eq_self]
      have hupd_5 : Function.update wk k (z k) = mixConf x z (k.val + 1) := funext fun m => by
        by_cases hm : m = k
        · subst hm; simp [mixConf]
        · simp [wk, mixConf, hm]; split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
      have hfr1 : ∀ t (ht : t < L 1), min (x k 1).val (u2 1).val ≤ t → t ≤ max (x k 1).val (u2 1).val →
          ∀ j, j ≠ k → wk j ≠ setCoord (x k) 1 t ht := fun t ht h1 h2 j hj heq => by
        have hd := (hsp.2.2.1 k).1; dsimp only [wk, mixConf] at heq; split_ifs at heq with hjk
        · exact hz'.2.1 j k 0 (by simpa [setCoord] using congr_arg Fin.val (congr_fun heq 0))
        · have hsep := hG.2 k j hj.symm
          have hball : distInf (setCoord (x k) 1 t ht) (x k) ≤ p := (distInf_le_iff _ _ p).mpr fun i => by
            fin_cases i
            · simp [setCoord, natDist_self]
            · change natDist (setCoord (x k) 1 t ht 1).val (x k 1).val ≤ p
              rw [setCoord_self]; dsimp only; dsimp only [u2] at h1 h2
              rcases le_total (x k 1).val (shiftOf x k 1).val with hle | hle <;>
                simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hle, natDist] at h1 h2 hd ⊢ <;> omega
            · simp [setCoord, natDist_self]
          rw [← heq, distInf_symm] at hball; omega
      have hfr2 : ∀ t (ht : t < L 2), min (x k 2).val (u2 2).val ≤ t → t ≤ max (x k 2).val (u2 2).val →
          ∀ j, j ≠ k → wk j ≠ setCoord u1 2 t ht := fun t ht h1 h2 j hj heq => by
        have hd1 := (hsp.2.2.1 k).1; have hd2 := (hsp.2.2.1 k).2
        dsimp only [wk, mixConf] at heq; split_ifs at heq with hjk
        · exact hz'.2.1 j k 0 (by simpa [u1, setCoord] using congr_arg Fin.val (congr_fun heq 0))
        · have hsep := hG.2 k j hj.symm
          have hball : distInf (setCoord u1 2 t ht) (x k) ≤ p := (distInf_le_iff _ _ p).mpr fun i => by
            fin_cases i
            · simp [u1, setCoord, natDist_self]
            · simp [u1, setCoord]; exact hd1
            · change natDist (setCoord u1 2 t ht 2).val (x k 2).val ≤ p
              rw [setCoord_self]; dsimp only; dsimp only [u2] at h1 h2
              rcases le_total (x k 2).val (shiftOf x k 2).val with hle | hle <;>
                simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hle, natDist] at h1 h2 hd2 ⊢ <;> omega
          rw [← heq, distInf_symm] at hball; omega
      have hfr3 : ∀ t (ht : t < L 0), min (u2 0).val (z k 0).val ≤ t → t ≤ max (u2 0).val (z k 0).val →
          ∀ j, j ≠ k → wk j ≠ setCoord u2 0 t ht := fun t ht _ _ j hj heq => by
        have h1 := congr_arg Fin.val (congr_fun heq 1)
        simp only [setCoord, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)] at h1
        dsimp only [wk, mixConf] at h1; split_ifs at h1 with hjk
        · exact (hz'.2.2.1 j k).1 h1
        · exact (hsp.2.2.2 k j hj).1 h1.symm
      have hfr4 : ∀ t (ht : t < L 1), min (u2 1).val (z k 1).val ≤ t → t ≤ max (u2 1).val (z k 1).val →
          ∀ j, j ≠ k → wk j ≠ setCoord u3 1 t ht := fun t ht _ _ j hj heq => by
        have h0 := congr_arg Fin.val (congr_fun heq 0)
        simp only [u3, setCoord, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self] at h0
        dsimp only [wk, mixConf] at h0; split_ifs at h0 with hjk
        · exact hz'.2.2.2 j k (by intro he; subst he; omega) 0 h0
        · exact hz'.2.1 k j 0 h0.symm
      have hfr5 : ∀ t (ht : t < L 2), min (u2 2).val (z k 2).val ≤ t → t ≤ max (u2 2).val (z k 2).val →
          ∀ j, j ≠ k → wk j ≠ setCoord u4 2 t ht := fun t ht _ _ j hj heq => by
        have h0 := congr_arg Fin.val (congr_fun heq 0)
        simp only [u4, u3, setCoord, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self] at h0
        dsimp only [wk, mixConf] at h0; split_ifs at h0 with hjk
        · exact hz'.2.2.2 j k (by intro he; subst he; omega) 0 h0
        · exact hz'.2.1 k j 0 h0.symm
      have hs1 := line_diff_sq_le_sum f wk k 1 hother (x k) (x k 1).isLt (u2 1).isLt hfr1
      rw [setCoord_same_val (x k) 1 (x k 1).isLt] at hs1
      have hs2 := line_diff_sq_le_sum f wk k 2 hother u1 (u1 2).isLt (u2 2).isLt
        (by simpa [u1, setCoord] using hfr2)
      rw [setCoord_same_val u1 2 (u1 2).isLt, hu2_eq, show (u1 2).val = (x k 2).val by simp [u1, setCoord]] at hs2
      have hs3 := line_diff_sq_le_sum f wk k 0 hother u2 (u2 0).isLt (z k 0).isLt hfr3
      rw [setCoord_same_val u2 0 (u2 0).isLt] at hs3
      have hs4 := line_diff_sq_le_sum f wk k 1 hother u3 (u3 1).isLt (z k 1).isLt
        (by simpa [u3, setCoord] using hfr4)
      rw [setCoord_same_val u3 1 (u3 1).isLt, show (u3 1).val = (u2 1).val by simp [u3, setCoord]] at hs4
      have hs5 := line_diff_sq_le_sum f wk k 2 hother u4 (u4 2).isLt (z k 2).isLt
        (by simpa [u4, u3, setCoord] using hfr5)
      rw [setCoord_same_val u4 2 (u4 2).isLt, hu5_eq, show (u4 2).val = (u2 2).val by simp [u4, u3, setCoord]] at hs5
      have hsub_s : ∀ {a0 b0 : ℕ} (_i : Fin 3), (c k _i).val * s ≤ a0 → a0 < ((c k _i).val + 1) * s →
          (c k _i).val * s ≤ b0 → b0 < ((c k _i).val + 1) * s →
          (natDist a0 b0 : ℝ) ≤ (s : ℝ) := fun {_ _} _ ha1 ha2 hb1 hb2 => by
        exact_mod_cast (show natDist _ _ ≤ s by rw [Nat.add_mul, one_mul] at ha2 hb2; unfold natDist; omega)
      have hcs5 : ∀ a0 b0 c0 d0 e0 : ℝ, (a0 + b0 + c0 + d0 + e0) ^ 2 ≤ 5 * (a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 + e0 ^ 2) := fun a0 b0 c0 d0 e0 => by
        nlinarith [sq_nonneg (a0 - b0), sq_nonneg (a0 - c0), sq_nonneg (a0 - d0), sq_nonneg (a0 - e0),
          sq_nonneg (b0 - c0), sq_nonneg (b0 - d0), sq_nonneg (b0 - e0),
          sq_nonneg (c0 - d0), sq_nonneg (c0 - e0), sq_nonneg (d0 - e0)]
      have hlen1 := hsub_s 1 (hG.1 k 1).1 (hG.1 k 1).2 (hsp.2.1 k 1).1 (hsp.2.1 k 1).2
      have hlen2 := hsub_s 2 (hG.1 k 2).1 (hG.1 k 2).2 (hsp.2.1 k 2).1 (hsp.2.1 k 2).2
      have hlen3 := hsub_s 0 (hsp.2.1 k 0).1 (hsp.2.1 k 0).2 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 0).1 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 0).2
      have hlen4 := hsub_s 1 (hsp.2.1 k 1).1 (hsp.2.1 k 1).2 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 1).1 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 1).2
      have hlen5 := hsub_s 2 (hsp.2.1 k 2).1 (hsp.2.1 k 2).2 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 2).1 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 2).2
      have hsum_le : ∀ {i : Fin 3} (a0 b0 : ℕ) (w0 : Box3 L) (d : Fin 3),
          (c k i).val * s ≤ a0 → a0 < ((c k i).val + 1) * s →
          (c k i).val * s ≤ b0 → b0 < ((c k i).val + 1) * s →
          (∑ t : Fin (L d), if min a0 b0 ≤ t.val ∧ t.val < max a0 b0 then edgeDiffSq f (Function.update wk k (Function.update w0 d t)) k d else 0) ≤
          ∑ t : Fin (L d), if (c k i).val * s ≤ t.val ∧ t.val < ((c k i).val + 1) * s then edgeDiffSq f (Function.update wk k (Function.update w0 d t)) k d else 0 :=
        fun a0 b0 _ _ h1 h2 h3 h4 => Finset.sum_le_sum fun t _ => by
          by_cases hm : min a0 b0 ≤ t.val ∧ t.val < max a0 b0
          · rw [ite_eq_left hm, ite_eq_left (by omega)]
          · rw [ite_eq_right hm]; split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]
      have hsum_le_p : ∀ {i : Fin 3} (a0 b0 : ℕ) (w0 : Box3 L),
          (c k i).val * s ≤ a0 → a0 < ((c k i).val + 1) * s →
          (c k i).val * s ≤ b0 → b0 < ((c k i).val + 1) * s → natDist b0 a0 ≤ p →
          (∑ t : Fin (L i), if min a0 b0 ≤ t.val ∧ t.val < max a0 b0 then edgeDiffSq f (Function.update wk k (Function.update w0 i t)) k i else 0) ≤
          ∑ t : Fin (L i), if (c k i).val * s ≤ t.val ∧ t.val < ((c k i).val + 1) * s ∧ natDist t.val a0 ≤ p
            then edgeDiffSq f (Function.update wk k (Function.update w0 i t)) k i else 0 :=
        fun a0 b0 _ h1 h2 h3 h4 hp_d => Finset.sum_le_sum fun t _ => by
          by_cases hm : min a0 b0 ≤ t.val ∧ t.val < max a0 b0
          · rw [ite_eq_left hm, ite_eq_left ⟨by omega, by omega, by unfold natDist at hp_d ⊢; omega⟩]
          · rw [ite_eq_right hm]; split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]
      have h5_eq : ∀ t : Fin (L 2), Function.update u4 2 t = Function.update (z k) 2 t := fun t => by
        funext i; fin_cases i <;> simp [u4, u3, setCoord]
      have htele_eq : f (mixConf x z (k.val + 1)) - f (mixConf x z k.val) =
          (f (Function.update wk k u1) - f (Function.update wk k (x k))) +
          (f (Function.update wk k u2) - f (Function.update wk k u1)) +
          (f (Function.update wk k u3) - f (Function.update wk k u2)) +
          (f (Function.update wk k u4) - f (Function.update wk k u3)) +
          (f (Function.update wk k (z k)) - f (Function.update wk k u4)) := by
        rw [← hupd_5, hupd_0]; ring
      rw [htele_eq]
      have h1_b := hs1.trans (mul_le_mul hlen1 (hsum_le_p _ _ _ (hG.1 k 1).1 (hG.1 k 1).2 (hsp.2.1 k 1).1 (hsp.2.1 k 1).2 (hsp.2.2.1 k).1)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]) hs_r_pos.le)
      have h2_b := hs2.trans (mul_le_mul hlen2 (hsum_le_p _ _ _ (hG.1 k 2).1 (hG.1 k 2).2 (hsp.2.1 k 2).1 (hsp.2.1 k 2).2 (hsp.2.2.1 k).2)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]) hs_r_pos.le)
      have h3_b := hs3.trans (mul_le_mul hlen3 (hsum_le _ _ _ 0 (hsp.2.1 k 0).1 (hsp.2.1 k 0).2 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 0).1 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 0).2)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]) hs_r_pos.le)
      have h4_b := hs4.trans (mul_le_mul hlen4 (hsum_le _ _ _ 1 (hsp.2.1 k 1).1 (hsp.2.1 k 1).2 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 1).1 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 1).2)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]) hs_r_pos.le)
      have h5_b := hs5.trans (mul_le_mul hlen5 (hsum_le _ _ _ 2 (hsp.2.1 k 2).1 (hsp.2.1 k 2).2 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 2).1 ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz'.1 k)).2 2).2)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]) hs_r_pos.le)
      simp_rw [h5_eq] at h5_b
      have hcs_app := hcs5
        (f (Function.update wk k u1) - f (Function.update wk k (x k)))
        (f (Function.update wk k u2) - f (Function.update wk k u1))
        (f (Function.update wk k u3) - f (Function.update wk k u2))
        (f (Function.update wk k u4) - f (Function.update wk k u3))
        (f (Function.update wk k (z k)) - f (Function.update wk k u4))
      linarith only [hcs_app, h1_b, h2_b, h3_b, h4_b, h5_b]
    calc ∑ x ∈ Good, ∑ z ∈ GoodZ x, (f x - f z) ^ 2
        ≤ ∑ x ∈ Good, ∑ z ∈ GoodZ x, (p : ℝ) * ∑ k : Fin p, (f (mixConf x z (k.val + 1)) - f (mixConf x z k.val)) ^ 2 :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun z hz => hpt_xz x hx z hz
      _ = (p : ℝ) * ∑ k : Fin p, ∑ q ∈ Good.sigma GoodZ, (f (mixConf q.1 q.2 (k.val + 1)) - f (mixConf q.1 q.2 k.val)) ^ 2 := by
          simp_rw [← Finset.mul_sum]; congr 1
          calc ∑ x ∈ Good, ∑ z ∈ GoodZ x, ∑ k : Fin p, (f (mixConf x z (k.val + 1)) - f (mixConf x z k.val)) ^ 2
              = ∑ q ∈ Good.sigma GoodZ, ∑ k : Fin p, (f (mixConf q.1 q.2 (k.val + 1)) - f (mixConf q.1 q.2 k.val)) ^ 2 :=
                Finset.sum_sigma' Good GoodZ (fun x z => ∑ k : Fin p, (f (mixConf x z (k.val + 1)) - f (mixConf x z k.val)) ^ 2)
            _ = ∑ k : Fin p, ∑ q ∈ Good.sigma GoodZ, (f (mixConf q.1 q.2 (k.val + 1)) - f (mixConf q.1 q.2 k.val)) ^ 2 :=
                Finset.sum_comm
      _ ≤ (p : ℝ) * ∑ k : Fin p, (5 * (s : ℝ) * (20 * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 1) * ∑ d : Fin 3, ∑ w ∈ Qp, edgeDiffSq f w k d)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
          have h1 := Finset.sum_le_sum fun q (hq : q ∈ Good.sigma GoodZ) =>
            hmove_k q.1 (Finset.mem_sigma.mp hq).1 q.2 (Finset.mem_sigma.mp hq).2 k
          rw [← Finset.mul_sum] at h1
          simp_rw [Finset.sum_add_distrib] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left (poincare_seg_count_le hp hs hGs c f k shiftOf (Good.sigma GoodZ)
            (fun q hq => ⟨hGood_sub (Finset.mem_sigma.mp hq).1, (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).1⟩)
            (fun q hq i => by
              have hxG := (Finset.mem_sigma.mp hq).1
              have h := (hshift_ex q.1 hxG).choose_spec.2.1 k i
              simpa [shiftOf, hxG] using h)
            (fun q hq => by
              have hxG := (Finset.mem_sigma.mp hq).1
              have h := (hshift_ex q.1 hxG).choose_spec.2.2.1 k
              simpa [shiftOf, hxG] using h)) (by positivity))
      _ = 100 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 2) * rawEnergyOn f Qp := by
          simp_rw [← Finset.mul_sum]; dsimp only [rawEnergyOn]; rw [pow_succ]; ring
  -- Step 2: Triangle inequality through `z ∈ GoodZ2 x y`!
  have hGood_card : (Good.card : ℝ) ≤ (s : ℝ) ^ (3 * p) := by
    exact_mod_cast (Finset.card_le_card hGood_sub).trans_eq hQ_card
  have hstep : ∀ x ∈ Good, ∀ y ∈ Good, (f x - f y) ^ 2 ≤
      (4 / (s : ℝ) ^ (3 * p)) * (2 * ∑ z ∈ GoodZ x, (f x - f z) ^ 2 + 2 * ∑ z ∈ GoodZ y, (f y - f z) ^ 2) := by
    intro x _ y _
    have htri : ∀ z ∈ GoodZ2 x y, (f x - f y) ^ 2 ≤ 2 * (f x - f z) ^ 2 + 2 * (f y - f z) ^ 2 := fun z _ => by
      nlinarith [sq_nonneg ((f x - f z) + (f y - f z))]
    have hsum := Finset.sum_le_sum htri
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hs1 : ∑ z ∈ GoodZ2 x y, (f x - f z) ^ 2 ≤ ∑ z ∈ GoodZ x, (f x - f z) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => sq_nonneg _
    have hs2 : ∑ z ∈ GoodZ2 x y, (f y - f z) ^ 2 ≤ ∑ z ∈ GoodZ y, (f y - f z) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
    have hlb := hcard_goodZ2 x y
    have hpos : 0 < (s : ℝ) ^ (3 * p) / 4 := by positivity
    calc (f x - f y) ^ 2
        = ((s : ℝ) ^ (3 * p) / 4)⁻¹ * (((s : ℝ) ^ (3 * p) / 4) * (f x - f y) ^ 2) := by field_simp [hpos.ne']
      _ ≤ ((s : ℝ) ^ (3 * p) / 4)⁻¹ * (((GoodZ2 x y).card : ℝ) * (f x - f y) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlb (sq_nonneg _)) (by positivity)
      _ ≤ (4 / (s : ℝ) ^ (3 * p)) * (2 * ∑ z ∈ GoodZ x, (f x - f z) ^ 2 + 2 * ∑ z ∈ GoodZ y, (f y - f z) ^ 2) := by
          rw [show ((s : ℝ) ^ (3 * p) / 4)⁻¹ = 4 / (s : ℝ) ^ (3 * p) by field_simp [hs_r_pos.ne']]
          exact mul_le_mul_of_nonneg_left (hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hs1 (by norm_num))
            (mul_le_mul_of_nonneg_left hs2 (by norm_num)))) (by positivity)
  calc ∑ x ∈ Good, ∑ y ∈ Good, (f x - f y) ^ 2
      ≤ ∑ x ∈ Good, ∑ y ∈ Good, (4 / (s : ℝ) ^ (3 * p)) *
          (2 * ∑ z ∈ GoodZ x, (f x - f z) ^ 2 + 2 * ∑ z ∈ GoodZ y, (f y - f z) ^ 2) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hstep x hx y hy
    _ = (16 / (s : ℝ) ^ (3 * p)) * (Good.card : ℝ) * ∑ x ∈ Good, ∑ z ∈ GoodZ x, (f x - f z) ^ 2 := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ (16 / (s : ℝ) ^ (3 * p)) * (s : ℝ) ^ (3 * p) * ∑ x ∈ Good, ∑ z ∈ GoodZ x, (f x - f z) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGood_card (by positivity))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = 16 * ∑ x ∈ Good, ∑ z ∈ GoodZ x, (f x - f z) ^ 2 := by field_simp [hs_r_pos.ne']
    _ ≤ 16 * (100 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 2) * rawEnergyOn f Qp) :=
        mul_le_mul_of_nonneg_left hsingle_xz (by norm_num)
    _ = 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 2) * rawEnergyOn f Qp := by ring

end Conjectures.EdgePublic.FerroThermalPressureLimits
