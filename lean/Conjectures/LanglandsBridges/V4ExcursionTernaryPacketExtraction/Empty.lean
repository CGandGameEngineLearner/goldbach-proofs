import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Trace
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Reindex

namespace ETP
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}

set_option maxHeartbeats 400000 in
theorem emptyWord (H : Rules W τ δ S) {m : ℕ} {y : Fin m → Γ} (hy : ok n W (base 1 y)) :
    single δ S y (word τ y []) = trOp τ δ S 1 := by
  let z := fun _ : Fin 1 => (1 : Γ)
  let s := fun _ : Fin (1+1) => (0 : Fin (m+1))
  have hz : ok n W (base 1 z) := valid (fun _ => W.one_mem) (by omega)
  have h : base 1 y ∘ s = base 1 z := by
    funext i
    cases i using Fin.cases <;> simp [s,z]
  have reg1 : reg τ z (fun x : Fin 1 → L => Matrix.trace ((x 0).val.val * per k τ 1)) := by
    have hg := wReg H z [0]
    unfold word at hg
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,z] using hg
  have eq := remap H hy hz h (liftBi H reg1)
  have e : per k τ 1 = 1 := by
    ext i j
    simp [per,Matrix.one_apply]
  refine Eq.trans ?_ eq
  unfold single
  apply congrArg (S _ _)
  funext x
  simp [word,liftF,Function.comp_def,s,z,e]

end
end ETP