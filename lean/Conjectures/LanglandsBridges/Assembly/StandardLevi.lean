import Conjectures.LanglandsBridges.Assembly.CentralFamily
namespace V1Assembly
open LiuJordan
noncomputable section
variable {L H Δ : Type} [Group L] [Group H] [Group Δ] [Finite Δ]
    {α : Δ →* MulAut H} {Z : Realization (SemidirectProduct H Δ α)}
    {τ : L →* SemidirectProduct H Δ α}

structure DominantChamber (Z : Realization (SemidirectProduct H Δ α)) where
  dom : Set (ℂˣ →* H)
  existsRep : ∀ a : ℂˣ →* H, AlgebraicCochar Z (SemidirectProduct.inl.comp a) →
    ∃ g : H, ∃ b ∈ dom, ∀ t, b t = g * a t * g⁻¹
  stable : ∀ b ∈ dom, ∀ δ, (α δ).toMonoidHom.comp b ∈ dom
  unique : ∀ a ∈ dom, ∀ b ∈ dom, ∀ g : H, (∀ t, a t * g = g * b t) → a = b

theorem standardize (T : MinimalSupport (centralFamily Z) τ)
    (C : DominantChamber Z) (onto : ∀ δ : Δ, ∃ w, (τ w).right = δ) :
    ∃ g : H, ∃ b ∈ C.dom,
      (∀ δ t, α δ (b t) = b t) ∧
      (∀ x : SemidirectProduct H Δ α,
        x ∈ T.M ↔ g * x.left * (α x.right g)⁻¹ ∈ coCentral b) ∧
      (∀ w, g * (τ w).left * (α (τ w).right g)⁻¹ ∈ coCentral b) ∧
      (∀ δ, ∀ x ∈ coCentral b, α δ x ∈ coCentral b) := by
  obtain ⟨a,ha,_,mem,_⟩ := geometricSupport T
  obtain ⟨g,b,hb,eq⟩ := C.existsRep a ha
  let y := fun x : SemidirectProduct H Δ α => g * x.left * (α x.right g)⁻¹
  have equiv (x : SemidirectProduct H Δ α) (t : ℂˣ) :
      b t * y x = y x * α x.right (b t) ↔
        a t * x.left = x.left * α x.right (a t) := by
    unfold y
    rw [eq,map_mul,map_mul,map_inv]
    simp only [mul_assoc,inv_mul_cancel_left]
    rw [mul_left_cancel_iff,← mul_assoc,← mul_assoc, mul_right_cancel_iff]
  have fixed (δ : Δ) (t : ℂˣ) : α δ (b t) = b t := by
    obtain ⟨w,rfl⟩ := onto δ
    have e := C.unique b hb _ (C.stable b hb (τ w).right) (y (τ w))
      (fun t => (equiv _ t).mpr ((mem _).mp (T.contains ⟨w,rfl⟩) t))
    exact DFunLike.congr_fun e.symm t
  have good (x : SemidirectProduct H Δ α) : x ∈ T.M ↔ y x ∈ coCentral b := by
    rw [mem,coCentral_iff]
    exact forall_congr' fun t => by rw [← equiv,fixed]
  refine ⟨g,b,hb,fixed,good,fun w => (good _).mp (T.contains ⟨w,rfl⟩),?_⟩
  intro δ x hx
  apply (coCentral_iff b _).mpr
  intro t
  simpa only [map_mul,fixed] using congrArg (α δ) ((coCentral_iff b x).mp hx t)
#print axioms standardize
end
end V1Assembly
