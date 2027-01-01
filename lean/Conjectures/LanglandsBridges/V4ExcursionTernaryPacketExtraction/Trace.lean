import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Poly

namespace ETP
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}

def word (τ : Γ →* Equiv.Perm (Fin n)) {m : ℕ} (y : Fin m → Γ)
    (w : List (Fin m)) (x : Fin m → L) :=
  Matrix.trace ((w.map (fun i => (x i).val.val * per k τ (y i))).prod)

private theorem actShift (H : Rules W τ δ S) (g : Γ) (b : L) :
    (δ g b).val.val * per k τ g = per k τ g * b.val.val := by
  ext i j
  have eq (u : Fin n) : i = τ g u ↔ u = τ g⁻¹ i := by
    rw [map_inv]
    exact eq_comm.trans (Equiv.eq_symm_apply (τ g)).symm
  simp only [Matrix.mul_apply,per,Matrix.of_apply,eq,H.act,map_inv]
  simp [mul_ite,ite_mul]

private theorem perComp (k : Type) [Field k] (τ : Γ →* Equiv.Perm (Fin n)) (g h : Γ) :
    per k τ (g*h) = per k τ g * per k τ h := by
  ext i j
  simp [Matrix.mul_apply,per,mul_ite]

theorem wMul (H : Rules W τ δ S) (a b : L) (g h : Γ) :
    (a * δ g b).val.val * per k τ (g*h) = (a.val.val * per k τ g) * (b.val.val * per k τ h) := by
  change (a.val.val * (δ g b).val.val) * per k τ (g*h) = _
  rw [perComp, ← mul_assoc, mul_assoc _ (δ g b).val.val,actShift H]
  simp only [mul_assoc]

private theorem wordPol {m : ℕ} (y : Fin m → Γ) (w : List (Fin m)) (i j : Fin n) :
    pol L (fun x => ((w.map (fun a => (x a).val.val * per k τ (y a))).prod) i j) := by
  induction w generalizing i j with
  | nil => exact pc ((1 : Mat k n) i j)
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.mul_apply]
    exact ps _ fun s => pm (ps _ fun r => pm (px a (true,i,r)) (pc ((per k τ (y a)) r s))) (ih s j)

set_option maxHeartbeats 400000 in
theorem wReg (H : Rules W τ δ S) {m : ℕ} (y : Fin m → Γ) (w : List (Fin m)) :
    reg τ y (word (L := L) τ y w) := by
  constructor
  · exact ps _ fun i => wordPol (τ := τ) y w i i
  intro a x b hb
  have step (i : Fin m) : (b i).val.val * per k τ (y i) =
      a.val.val * ((x i).val.val * per k τ (y i)) * a.val.inv := by
    rw [hb i, ← show (δ (y i) a⁻¹).val.val =
      Matrix.of (fun s r => a.val.inv (τ (y i)⁻¹ s) (τ (y i)⁻¹ r)) from actEq H _ _,
      mul_assoc _ (δ (y i) a⁻¹).val.val,actShift H]
    simp only [mul_assoc]
    rfl
  have allw : (w.map (fun i => (b i).val.val * per k τ (y i))).prod =
      a.val.val * (w.map (fun i => (x i).val.val * per k τ (y i))).prod * a.val.inv := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [ih,step i]
      simp only [mul_assoc]
      rw [← mul_assoc a.val.inv a.val.val,Units.inv_val,one_mul]
  unfold word
  rw [allw]
  exact Matrix.trace_units_conj a.val _

end
end ETP