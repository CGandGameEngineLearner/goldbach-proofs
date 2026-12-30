import Mathlib

theorem Conjectures.LanglandsBridges.V23Part3ConstantFieldShtukaIntertwiners : (by
  classical
  exact
    ∀ (G : Type) [Group G] (τ : G →* G) (n : ℕ)
      (a₀ b₀ : G) (a b : Fin n → G),
      let norm := fun (h : G) (u : Fin n → G) =>
        h * τ ((List.finRange n).foldl (fun c i => u i * τ c) 1)
      let arrows := fun z : Fin (n+1) → G =>
        a₀ * τ (z (Fin.last n)) = z 0 * b₀ ∧
        ∀ i : Fin n, a i * τ (z i.castSucc) = z i.succ * b i
      ∀ g : G, ((norm a₀ a * (τ^[n+1]) g = g * norm b₀ b) ↔
        (∃! z : Fin (n+1) → G, z 0 = g ∧ arrows z))) := by
  intro G _ τ n a₀ b₀ a b norm arrows g
  let P (m : ℕ) (u : Fin m → G) :=
    (List.finRange m).foldl (fun c i => u i * τ c) 1
  have ps (m : ℕ) (u : Fin (m+1) → G) :
      P (m+1) u = u (Fin.last m) * τ (P m (fun i => u i.castSucc)) := by
    simp only [P, List.finRange_succ_last, List.foldl_append, List.foldl_map,
      List.foldl_cons, List.foldl_nil]
  have aux (m : ℕ) (u v : Fin m → G) (z : Fin (m+1) → G)
      (h : ∀ i : Fin m, u i * τ (z i.castSucc) = z i.succ * v i) :
      P m u * τ^[m] (z 0) = z (Fin.last m) * P m v := by
    induction m with
    | zero => simp [P]
    | succ m ih =>
      have e := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
        (fun i => z i.castSucc) (fun i => h i.castSucc)
      simp only [Fin.castSucc_zero] at e
      rw [ps, ps, Function.iterate_succ_apply', mul_assoc, ← map_mul, e, map_mul,
        ← mul_assoc, h, Fin.succ_last, mul_assoc]
  let z : Fin (n+1) → G := fun i =>
    Fin.induction (motive := fun _ => G) g (fun j x => a j * τ x * (b j)⁻¹) i
  have hz : z 0 = g := by simp [z]
  have hs (i : Fin n) : a i * τ (z i.castSucc) = z i.succ * b i := by
    simp [z, Fin.induction_succ]
  have e := aux n a b z hs
  rw [hz] at e
  have iff : norm a₀ a * (τ^[n+1]) g = g * norm b₀ b ↔
      a₀ * τ (z (Fin.last n)) = z 0 * b₀ := by
    change a₀ * τ (P n a) * τ^[n+1] g = g * (b₀ * τ (P n b)) ↔ _
    rw [Function.iterate_succ_apply', mul_assoc, ← map_mul, e, map_mul,
      ← mul_assoc, ← mul_assoc, mul_right_cancel_iff, hz]
  have uniq (y : Fin (n+1) → G) (hy : y 0 = g ∧ arrows y) : y = z := by
    funext i
    induction i using Fin.induction with
    | zero => exact hy.1.trans hz.symm
    | succ i ih =>
      apply mul_right_cancel (b := b i)
      rw [← hy.2.2, ← hs, ih]
  constructor
  · intro e'
    exact ⟨z, ⟨hz, iff.mp e', hs⟩, uniq⟩
  · rintro ⟨y,hy,_⟩
    rw [uniq y hy] at hy
    exact iff.mpr hy.2.1
