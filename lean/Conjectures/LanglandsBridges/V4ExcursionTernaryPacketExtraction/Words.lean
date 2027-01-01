import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Trace
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Contract
namespace ETP
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}

variable (H : Rules W τ δ S)
include H

set_option maxHeartbeats 400000 in
theorem words (num : ℕ) {m : ℕ} (y : Fin m → Γ) (i : Fin m) (w : List (Fin m))
    (hy : ∀ u, y u ∈ W) (hw : w.length ≤ num) (h : m+1+w.length ≤ 2*(n^2+3)) :
    single δ S y (word τ y (i::w)) = trOp τ δ S ((List.map y (i::w)).prod) := by
  induction num generalizing m with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    let q := fun _ : Fin 1 => i
    have hq : ok n W (base 1 (y ∘ q)) := valid (fun _ => hy _) (by omega)
    have hj := reindex H q (valid hy (n := n) (by omega)) hq (wReg H (y ∘ q) [0])
    unfold word at hj ⊢
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hj ⊢
    exact hj
  | succ num ih =>
    cases w with
    | nil =>
      let q := fun _ : Fin 1 => i
      have hq : ok n W (base 1 (y ∘ q)) := valid (fun _ => hy _) (by omega)
      have hj := reindex H q (valid hy (n := n) (by omega)) hq (wReg H (y ∘ q) [0])
      unfold word at hj ⊢
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hj ⊢
      exact hj
    | cons j w =>
      let z := base (y i * y j) y
      have hz : ∀ u, z u ∈ W := by
        intro u
        cases u using Fin.cases with
        | zero => exact W.mul_mem (hy i) (hy j)
        | succ u => simpa only [z,base_succ] using hy u
      rw [List.length_cons] at hw h
      have he := ih z 0 (w.map Fin.succ) hz (by rw [List.length_map];omega)
        (by rw [List.length_map];omega)
      have hc := contract H (valid hy (by omega)) i j (valid hz (by omega))
        (wReg H z (0 :: w.map Fin.succ))
      have eg : (List.map z (0 :: w.map Fin.succ)).prod = (List.map y (i :: j :: w)).prod := by
        simp only [z,List.map_cons,List.map_map,List.prod_cons, Function.comp_def,base_zero,base_succ,mul_assoc]
      rw [← eg,← he, ← hc]
      unfold single
      apply congrArg (S _ _)
      funext x
      unfold liftF word
      simp only [z,List.map_cons,List.map_map,List.prod_cons, Function.comp_def,base_zero,base_succ,wMul H]
      simp only [mul_assoc]

end
end ETP
