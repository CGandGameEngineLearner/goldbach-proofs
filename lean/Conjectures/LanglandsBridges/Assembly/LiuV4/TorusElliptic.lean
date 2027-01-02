import Conjectures.LanglandsBridges.Assembly.LiuV4.TorusSemisimple
namespace LiuGlobalTransfer
set_option maxHeartbeats 6000000
variable {k Γ : Type} [Field k] [IsAlgClosed k] [Group Γ] {n r : ℕ}
    {G : Subgroup (TcV.Mat n k)ˣ} {u : Fin n → TcV.X r}

theorem torusElliptic (gm : TcV.Model G u) (W : Set Γ)
    (τ : Γ →* Equiv.Perm (Fin n)) (ρ : Γ → G)
    (dense : ∀ g, ∃ z ∈ W, τ z = τ g) : Dual.Ell W τ ρ := by
  classical
  have comm (x y : G) : x*y=y*x := by
    obtain ⟨a,ha⟩ := (TcV.classification gm x.val).mp x.property
    obtain ⟨b,hb⟩ := (TcV.classification gm y.val).mp y.property
    apply Dual.ext
    change x.val.val*y.val.val = y.val.val*x.val.val
    rw [ha,hb]
    unfold TcV.T
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  refine ⟨{1},?_⟩
  intro b hb
  refine ⟨1,Finset.mem_singleton_self _,Subgroup.mem_center_iff.mpr (fun x => comm x _),?_⟩
  intro g
  obtain ⟨z,hz,e⟩ := dense g
  rw [inv_one,mul_one,← e]
  have c := congrArg (fun a:G => a.val.val) (comm b (ρ z))
  change b.val.val * (ρ z).val.val = (ρ z).val.val * b.val.val at c
  have d := congrArg (fun m => (ρ z).val.inv * m) ((hb z hz).symm.trans c)
  simpa only [← mul_assoc,(ρ z).val.inv_val,one_mul] using d
#print axioms torusElliptic
end LiuGlobalTransfer
