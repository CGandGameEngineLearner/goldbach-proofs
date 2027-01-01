import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Reindex
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Eigen
namespace ETP
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}

open Matrix
variable [IsAlgClosed k] [Infinite k]
def pack (W : Subgroup Γ) (τ : Γ →* Equiv.Perm (Fin n)) (δ : Γ →* MulAut L)
    (S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d) : Set (Mat k d) :=
  {a | ∃ (m : ℕ) (y : Fin m → Γ) (f : (Fin m → L) → k),
    small n W y ∧ reg τ y f ∧ a = single δ S y f}

def fun1 (δ : Γ →* MulAut L) (S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d)
    (g : Γ) (f : (Fin 1 → L) → k) := single δ S (fun _ => g) f

def valAt (x : Fin d → k) (i : Fin d) (a : Mat k d) := a.mulVec x i / x i

theorem valAt_eq {x : Fin d → k} {i : Fin d} (hi : x i ≠ 0) {a : Mat k d} {c : k}
    (he : a.mulVec x = c • x) : valAt x i a = c := by
  unfold valAt
  rw [he,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hi]

set_option maxHeartbeats 400000 in
theorem extract {P : Type} (fr : P → Set Γ) (t : P → L) (hd : 0 < d)
    (hfr : ∀ v, fr v ⊆ (W : Set Γ))
    (hComm : ∀ a ∈ pack W τ δ S, ∀ b ∈ pack W τ δ S, a*b = b*a)
    (hsing : ∀ (m : ℕ) (v : Fin m → P) (g : Fin m → Γ) (f : Fin m → (Fin 1 → L) → k)
        (c : Fin m → k), (∀ i, g i ∈ fr (v i) ∧ reg τ (fun _ => g i) (f i)) →
      Matrix.det (∑ i, c i • (fun1 δ S (g i) (f i) - f i (fun _ => t (v i)) • (1 : Mat k d))) = 0) :
    ∃ (x : Fin d → k) (i : Fin d), x i ≠ 0 ∧
      (∀ m (y : Fin m → Γ), small n W y → ∀ (f : (Fin m → L) → k), reg τ y f →
        (single δ S y f).mulVec x = valAt x i (single δ S y f) • x) ∧
      (∀ v, ∀ g ∈ fr v, ∀ f, reg τ (fun _ => g) f →
        valAt x i (fun1 δ S g f) = f (fun _ => t v)) := by
  classical
  let N : Set (Mat k d) := {a | ∃ v, ∃ g ∈ fr v, ∃ f : (Fin 1 → L) → k,
    reg τ (fun _ => g) f ∧ a = fun1 δ S g f - f (fun _ => t v) • 1}
  have hs : N ⊆ Submodule.span k (pack W τ δ S ∪ {1}) := by
    rintro _ ⟨v,g,hg,f,hf,rfl⟩
    refine Submodule.sub_mem _ (Submodule.subset_span (Or.inl ?_)) ?_
    · exact ⟨1,fun _ => g,f,⟨by omega,fun _ => hfr v hg⟩,hf,rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
  have hz (a) (ha : a ∈ Submodule.span k N) : a.det = 0 := by
    obtain ⟨m,c,e,rfl⟩ := Submodule.mem_span_set'.mp ha
    have he : ∀ j, ∃ v, ∃ g ∈ fr v, ∃ f : (Fin 1 → L) → k,
        reg τ (fun _ => g) f ∧ (e j).val = fun1 δ S g f - f (fun _ => t v) • 1 := fun j => (e j).property
    choose v g hg f hf heq using he
    simp_rw [heq]
    exact hsing m v g f c fun j => ⟨hg j,hf j⟩
  obtain ⟨x,hx,he,h0⟩ := eigen k d hd _ _ hComm hs hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  refine ⟨x,i,hi,?_,?_⟩
  · intro m y hy f hf
    obtain ⟨c,hc⟩ := he _ ⟨m,y,f,hy,hf,rfl⟩
    rw [valAt_eq hi hc]
    exact hc
  · intro v g hg f hf
    have z := h0 _ ⟨v,g,hg,f,hf,rfl⟩
    rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at z
    exact valAt_eq hi z

end
end ETP
