import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Reindex
namespace ETP
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}

variable (H : Rules W τ δ S) {m r : ℕ}
include H
theorem ternary {y : Fin m → Γ} {z : Fin r → Γ} {g : (Fin r → L) → k}
    (hy : ok n W y) (hz : ok n W z) (a b c : Fin r → Fin m)
    (e : (fun i => y (a i) * (y (b i))⁻¹ * y (c i)) = z) (hg : bi δ z g) :
    S m y (fun x => g (fun i => x (a i) * δ (y (a i) * (y (b i))⁻¹)
        ((x (b i))⁻¹ * x (c i)))) = S r z g := by
  subst z
  exact H.tern _ _ hy _ _ _ _ hz g hg

theorem contract {y : Fin m → Γ} (hy : ok n W (base 1 y)) (i j : Fin m)
    (hz : ok n W (base 1 (base (y i * y j) y))) {f : (Fin (m+1) → L) → k}
    (hf : reg τ (base (y i * y j) y) f) :
    single δ S y (fun x => f (base (x i * δ (y i) (x j)) x)) =
      single δ S (base (y i * y j) y) f := by
  let a := base (0 : Fin (m+1)) (base i.succ Fin.succ)
  let b := base (0 : Fin (m+1)) (base 0 (Fin.succ : Fin m → Fin (m+1)))
  let c := base (0 : Fin (m+1)) (base j.succ Fin.succ)
  let v := base (1 : Γ) y
  have e : (fun u => v (a u) * (v (b u))⁻¹ * v (c u)) = base 1 (base (y i * y j) y) := by
    funext u
    cases u using Fin.cases with
    | zero => simp [a,b,c,v]
    | succ u => cases u using Fin.cases <;> simp only [a,b,c,v,base_zero,base_succ,inv_one,mul_one,mul_inv_cancel,one_mul]
  unfold single
  rw [← ternary H hy hz a b c e (liftBi H hf)]
  apply congrArg (S _ _)
  funext x
  unfold liftF
  apply congrArg f
  funext u
  cases u using Fin.cases with
  | zero =>
    simp only [a,b,c,v, base_zero,base_succ,inv_one,mul_one,map_one,MulAut.one_apply,
      inv_mul_cancel, map_mul, MulAut.mul_apply]
    group
  | succ u =>
    simp [a,b,c,v]

end
end ETP
