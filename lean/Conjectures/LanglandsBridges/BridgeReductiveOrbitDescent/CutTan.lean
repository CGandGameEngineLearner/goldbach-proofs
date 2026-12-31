import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Stable
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Project
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.GLTan

namespace ODesc

theorem cutTan {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ) {m : ℕ}
    (ht : ∀ X ∈ alg H, (∀ Y ∈ alg H, Matrix.trace (X * Y) = 0) → X = 0)
    (B : Fin m → Mat k n) (bh : ∀ i, mat (B i) ∈ pts H)
    (v : TX n m → k) (hv : Tang (orb ⊤ B) (tup B) v)
    (hg : ∀ i, Tang (pts H) (mat (B i)) (fun j => v (i,j))) :
    ∃ Y ∈ alg H, ∀ i : TX n m, v i = (Y * B i.1 - B i.1 * Y) i.2.1 i.2.2 := by
  have hB : tup B ∈ orb ⊤ B := by
    refine ⟨1, ?_⟩
    funext i
    simp [tup, conjT]
  obtain ⟨X, hX⟩ := glTan B (tup B) v hB hv
  change ∀ i a b, v (i,a,b) = (X * B i - B i * X) a b at hX
  obtain ⟨Y, hY, hp⟩ := project H (invar H) ht X
  refine ⟨Y, hY, ?_⟩
  rintro ⟨i,a,b⟩
  change v (i,a,b) = (Y * B i - B i * Y) a b
  obtain ⟨g, he⟩ := bh i
  have hb : B i = g.val.val := by
    ext u w
    exact (congrFun he (u,w)).symm
  have h := hg i
  have heq : (fun j : IX n => v (i,j)) = mat (X * B i - B i * X) := by
    funext j
    exact hX i j.1 j.2
  rw [heq, hb] at h
  rw [hX, hb, hp g (rightTan H g _ h)]

end ODesc
