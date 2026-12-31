import Conjectures.LanglandsBridges.Assembly.IwasawaData
namespace V1Assembly
set_option maxHeartbeats 1200000
variable {T M : Type} [Group T] [Group M]

theorem parabolicLocal (P₀ K₀ : Subgroup T) (K : Subgroup M)
    (π : P₀ →* M) (sec : M →* P₀) (lift : T → P₀)
    (hπ : ∀ m, π (sec m) = m)
    (hcap : ∀ p : P₀, p.val ∈ K₀ → π p ∈ K)
    (hf : ∀ x, (lift x).val⁻¹*x ∈ K₀)
    (hk : ∀ k ∈ K, (sec k).val ∈ K₀) :
    let U := π.ker.map P₀.subtype
    let ι := P₀.subtype.comp sec
    let q := fun x => π (lift x)
    let loc := DoubleCoset.mk U K₀
    (∀ k ∈ K, ι k ∈ K₀) ∧
    (∀ m, ι m ∈ Subgroup.normalizer (U : Set T)) ∧
    (∀ x y, loc (ι x) = loc (ι y) → (↑x : M ⧸ K) = ↑y) ∧
    (∀ x, loc x = loc (ι (q x))) := by
  intro U ι q loc
  have conj (p : P₀) (x : T) (h : x ∈ U) : p.val*x*p.val⁻¹ ∈ U := by
    obtain ⟨u,hu,rfl⟩ := h
    refine ⟨p*u*p⁻¹,?_,rfl⟩
    change π u = 1 at hu
    change π _ = 1
    simp [hu]
  refine ⟨hk, ?_, ?_, ?_⟩
  · intro m x
    constructor
    · exact conj (sec m) x
    · intro h
      have hh := conj (sec m)⁻¹ _ h
      change (ι m)⁻¹ * (ι m * x * (ι m)⁻¹) * ((ι m)⁻¹)⁻¹ ∈ U at hh
      simpa [mul_assoc] using hh
  · intro x y he
    obtain ⟨_,⟨u,hu,rfl⟩,k,hk₀,eq⟩ := DoubleCoset.eq.mp he
    change π u = 1 at hu
    have h : ((sec x)⁻¹ * u⁻¹ * sec y).val ∈ K₀ := by
      change (ι x)⁻¹ * (P₀.subtype u)⁻¹ * ι y ∈ K₀
      rw [eq]
      simpa [mul_assoc] using hk₀
    apply QuotientGroup.eq.mpr
    simpa only [map_mul,map_inv,hπ,hu,inv_one,mul_one] using hcap ((sec x)⁻¹ * u⁻¹ * sec y) h
  · intro x
    symm
    refine DoubleCoset.eq.mpr ⟨_, ⟨lift x * (sec (q x))⁻¹, ?_, rfl⟩, _, hf x, ?_⟩
    · change π _ = 1
      rw [map_mul,map_inv,hπ]
      exact mul_inv_cancel _
    · change x = (lift x).val * (ι (q x))⁻¹ * ι (q x) * ((lift x).val⁻¹*x)
      group
#print axioms parabolicLocal
end V1Assembly
