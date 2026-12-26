import Mathlib

theorem Conjectures.GeneralizedRamanujan.ShellComparison : (by
  classical
  exact ∀ (d : ℕ) (w : ℕ → ℝ), (∀ n, 0 ≤ w n) → Summable (fun n => ((n+1:ℕ):ℝ)^d*w n) → Summable (fun x : Fin d → ℕ => w (∑ i, x i))) := by
  classical
  intro d w hw hsum
  have hg : ∀ n : ℕ, 0 ≤ ((n+1:ℕ):ℝ)^d * w n := fun n =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) d) (hw n)
  refine summable_of_sum_le (f := fun x : Fin d → ℕ => w (∑ i, x i))
    (c := ∑' t : ℕ, ((t+1:ℕ):ℝ)^d * w t)
    (fun x => hw (∑ i, x i)) ?_
  intro F
  let S : Finset ℕ := F.image (fun x : Fin d → ℕ => ∑ i, x i)
  have hfib : ∀ t ∈ S,
      ∑ x ∈ F.filter (fun x : Fin d → ℕ => ∑ i, x i = t), w (∑ i, x i)
        ≤ ((t+1:ℕ):ℝ)^d * w t := by
    intro t ht
    have hconst : ∑ x ∈ F.filter (fun x : Fin d → ℕ => ∑ i, x i = t), w (∑ i, x i)
        = ((F.filter (fun x : Fin d → ℕ => ∑ i, x i = t)).card : ℝ) * w t := by
      have h1 : ∑ x ∈ F.filter (fun x : Fin d → ℕ => ∑ i, x i = t), w (∑ i, x i)
          = ∑ x ∈ F.filter (fun x : Fin d → ℕ => ∑ i, x i = t), w t := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (hw t)
    have hcard : (F.filter (fun x : Fin d → ℕ => ∑ i, x i = t)).card ≤ (t+1)^d := by
      let f : (Fin d → ℕ) → (Fin d → Fin (t+1)) :=
        fun x i => ⟨x i % (t+1), Nat.mod_lt _ (Nat.succ_pos t)⟩
      have hinj : Set.InjOn f ↑(F.filter (fun x : Fin d → ℕ => ∑ i, x i = t)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        funext i
        have hxle : x i ≤ t := by
          calc x i ≤ ∑ j, x j :=
                Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
            _ = t := hx.2
        have hyle : y i ≤ t := by
          calc y i ≤ ∑ j, y j :=
                Finset.single_le_sum (fun j _ => Nat.zero_le (y j)) (Finset.mem_univ i)
            _ = t := hy.2
        have hmod : x i % (t+1) = y i % (t+1) := by
          have h2 := congrFun hxy i
          exact congrArg Fin.val h2
        rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hxle),
            Nat.mod_eq_of_lt (Nat.lt_succ_of_le hyle)] at hmod
        exact hmod
      have hcardle := Finset.card_le_card_of_injOn f
        (fun x _ => Finset.mem_univ _) hinj
      simpa using hcardle
    exact_mod_cast hcard
  have hsplit : ∑ x ∈ F, w (∑ i, x i)
      = ∑ t ∈ S, ∑ x ∈ F.filter (fun x : Fin d → ℕ => ∑ i, x i = t), w (∑ i, x i) := by
    exact (Finset.sum_fiberwise_of_maps_to
      (s := F) (t := S) (g := fun x : Fin d → ℕ => ∑ i, x i)
      (fun x hx => Finset.mem_image_of_mem (fun x : Fin d → ℕ => ∑ i, x i) hx)
      (fun x => w (∑ i, x i))).symm
  calc
    ∑ x ∈ F, w (∑ i, x i)
        = ∑ t ∈ S, ∑ x ∈ F.filter (fun x : Fin d → ℕ => ∑ i, x i = t), w (∑ i, x i) := hsplit
    _ ≤ ∑ t ∈ S, ((t+1:ℕ):ℝ)^d * w t := Finset.sum_le_sum hfib
    _ ≤ ∑' t : ℕ, ((t+1:ℕ):ℝ)^d * w t := hsum.sum_le_tsum S (fun b _ => hg b)

