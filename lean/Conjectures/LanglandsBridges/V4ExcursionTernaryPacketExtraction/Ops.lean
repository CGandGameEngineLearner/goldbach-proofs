import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Poly
namespace ETP
noncomputable section

variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}
variable (H : Rules W τ δ S) {m r : ℕ} {y : Fin m → Γ} {z : Fin r → Γ}
    {f : (Fin m → L) → k} {g : (Fin r → L) → k}

private theorem okPair (hy : m ≤ n^2+3 ∧ ∀ i, y i ∈ W) (hz : r ≤ n^2+3 ∧ ∀ i, z i ∈ W) :
    ok n W (Fin.append y z) := by
  refine ⟨by have := hy.1; have := hz.1; omega, ?_⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · rw [Fin.append_left]; exact hy.2 i
  · rw [Fin.append_right]; exact hz.2 i

private theorem injRight (m r : ℕ) :
    Function.Injective (Fin.natAdd m : Fin r → Fin (m+r)) := by
  intro i j e
  apply Fin.ext
  have h := congrArg Fin.val e
  simpa using h

private theorem apart (i : Fin m) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd m j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = m + j.val at h
  omega

include H

theorem pairL (hy : m ≤ n^2+3 ∧ ∀ i, y i ∈ W) (hz : r ≤ n^2+3 ∧ ∀ i, z i ∈ W)
    (hf : bi δ y f) (hg : bi δ z g) : S m y f * S r z g = S r z g * S m y f := by
  let w := Fin.append y z
  have e₁ : w ∘ Fin.castAdd r = y := funext (Fin.append_left y z)
  have e₂ : w ∘ Fin.natAdd m = z := funext (Fin.append_right y z)
  have hf' : bi δ (w ∘ Fin.castAdd r) f := by rwa [e₁]
  have hg' : bi δ (w ∘ Fin.natAdd m) g := by rwa [e₂]
  have h₁ := H.disj _ w (okPair hy hz) _ _ _ _ (Fin.castAdd_injective _ _) (injRight m r)
    apart f g hf' hg'
  have h₂ := H.disj _ w (okPair hy hz) _ _ _ _ (injRight m r) (Fin.castAdd_injective _ _)
    (fun i j => (apart j i).symm) g f hg' hf'
  rw [e₁,e₂] at h₁ h₂
  rw [← h₁,← h₂]
  exact congrArg (S _ w) (funext fun _ => mul_comm _ _)

theorem mulL {g : (Fin m → L) → k} (hy : m ≤ n^2+3 ∧ ∀ i, y i ∈ W)
    (hf : bi δ y f) (hg : bi δ y g) : S m y (f*g) = S m y f * S m y g := by
  let q := Fin.append (id : Fin m → Fin m) id
  let w := y ∘ q
  have he : w = Fin.append y y := by
    refine funext (Fin.addCases (fun i => ?_) fun i => ?_) <;> simp only [w,q,Function.comp_apply,Fin.append_left,Fin.append_right,id_eq]
  have hw : ok n W w := he.symm ▸ okPair hy hy
  have e₁ : w ∘ Fin.castAdd m = y := by rw [he]; exact funext (Fin.append_left y y)
  have e₂ : w ∘ Fin.natAdd m = y := by rw [he]; exact funext (Fin.append_right y y)
  have hf' : bi δ (w ∘ Fin.castAdd m) f := by rwa [e₁]
  have hg' : bi δ (w ∘ Fin.natAdd m) g := by rwa [e₂]
  have h₁ := H.disj _ w hw _ _ _ _ (Fin.castAdd_injective _ _) (injRight m m)
    apart f g hf' hg'
  rw [e₁,e₂] at h₁
  have h₂ := H.remap m y ⟨by have := hy.1; omega,hy.2⟩ _ q hw _
    (bim (bire hf') (bire hg'))
  rw [← h₁,← h₂]
  apply congrArg (S m y)
  funext x
  have eq₁ : (x ∘ q) ∘ Fin.castAdd m = x := by funext i; simp only [q,Function.comp_apply,Fin.append_left,Fin.append_right,id_eq]
  have eq₂ : (x ∘ q) ∘ Fin.natAdd m = x := by funext i; simp only [q,Function.comp_apply,Fin.append_left,Fin.append_right,id_eq]
  exact congrArg₂ (· * ·) (congrArg f eq₁.symm) (congrArg g eq₂.symm)

end
end ETP