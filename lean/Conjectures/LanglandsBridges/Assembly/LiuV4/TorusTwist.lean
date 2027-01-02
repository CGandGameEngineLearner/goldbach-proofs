import Conjectures.LanglandsBridges.Assembly.LiuV4.TorusElliptic
namespace LiuGlobalTransfer
open PinEquivariant
variable {k Γ : Type} [Field k] [IsAlgClosed k] [Group Γ] {n r : ℕ}
    {G : Subgroup (TcV.Mat n k)ˣ} {u : Fin n → TcV.X r}
theorem torusTwSS (gm : TcV.Model G u) (τ : Γ →* Equiv.Perm (Fin n))
    (st : Dual.Stable G τ) (g : Γ) (x : G) : Dual.TwSS τ g x.val.val := by
  classical
  have prod (s : List ℕ) : ∃ y : G, y.val.val =
      (s.map fun i => act (τ (g^i)) x.val.val).prod := by
    induction s with
    | nil => exact ⟨1,rfl⟩
    | cons i s ih =>
      obtain ⟨a,ha,e⟩ := st (g^i) _ x.property
      obtain ⟨y,hy⟩ := ih
      refine ⟨⟨a,ha⟩ * y,?_⟩
      change a.val * y.val.val = _
      rw [e,hy,List.map_cons,List.prod_cons]
  let d := orderOf (τ g)
  refine ⟨d,orderOf_pos _,by rw [map_pow]; exact pow_orderOf_eq_one _,1,?_⟩
  intro i j ne
  obtain ⟨y,hy⟩ := prod (List.range d)
  obtain ⟨a,ea⟩ := (TcV.classification gm y.val).mp y.property
  rw [← hy,ea,Units.val_one,show (1 : (TcV.Mat n k)ˣ).inv = 1 from rfl,one_mul,mul_one]
  exact Matrix.diagonal_apply_ne _ ne
#print axioms torusTwSS
end LiuGlobalTransfer
