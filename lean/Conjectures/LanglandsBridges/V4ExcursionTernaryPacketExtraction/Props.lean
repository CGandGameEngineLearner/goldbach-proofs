import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Ops
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Extract
namespace ETP
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}

variable (H : Rules W τ δ S)
include H
open Matrix

theorem commPack : ∀ a∈pack W τ δ S, ∀ b∈pack W τ δ S, a*b = b*a := by
  rintro _ ⟨m,y,f,hy,hf,rfl⟩ _ ⟨r,z,g,hz,hg,rfl⟩
  exact pairL H (large hy) (large hz) (liftBi H hf) (liftBi H hg)

variable [IsAlgClosed k] [Infinite k]
theorem scalar (x : Fin d → k) (i : Fin d) (hi : x i ≠ 0)
    {m : ℕ} {y : Fin m → Γ} (hy : small n W y) (c : k) :
    valAt x i (single δ S y (fun _ => c)) = c := by
  apply valAt_eq hi
  change (S _ (base 1 y) (fun _ => c)).mulVec x = _
  rw [H.const _ _ (ceiling (large hy)), smul_mulVec,one_mulVec]

theorem ringL (x : Fin d → k) (i : Fin d) (hi : x i ≠ 0)
    {m : ℕ} {y : Fin m → Γ} (hy : small n W y)
    (f g : (Fin m → L) → k) (hf : reg τ y f) (hg : reg τ y g)
    (ef : (single δ S y f).mulVec x = valAt x i (single δ S y f) • x)
    (eg : (single δ S y g).mulVec x = valAt x i (single δ S y g) • x) :
    valAt x i (single δ S y (f+g)) = valAt x i (single δ S y f) + valAt x i (single δ S y g) ∧
    valAt x i (single δ S y (f*g)) = valAt x i (single δ S y f) * valAt x i (single δ S y g) := by
  have he₁ : single δ S y (f+g) = single δ S y f + single δ S y g :=
    H.plus _ _ (ceiling (large hy)) _ _ (liftBi H hf) (liftBi H hg)
  have he₂ : single δ S y (f*g) = single δ S y f * single δ S y g :=
    mulL H (large hy) (liftBi H hf) (liftBi H hg)
  constructor
  · apply valAt_eq hi
    rw [he₁, add_mulVec, ef, eg, add_smul]
  · apply valAt_eq hi
    rw [he₂, ← mulVec_mulVec, eg, mulVec_smul, ef, smul_smul, mul_comm]

end
end ETP
