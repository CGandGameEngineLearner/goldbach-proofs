import Conjectures.LanglandsBridges.Assembly.Relevel

namespace LiuEisenstein
noncomputable section
attribute [local instance] LeviSection.grp
variable {G : Type} [Group G] {Γ M Q : Subgroup G} {n : ℕ} {D : Chart n}

/-- Choose the initial lift *before* fixing the depth. A central character
retains a nonzero seed at every depth, including when the representative of
the trivial coset is not literally the identity. -/
theorem LeviSection.centralSeed (S : LeviSection D Γ M Q) (z : ℕ → Q) (ω : ℕ → ℂˣ)
    (central : ∀ t l, S.φ (S.proj (z t) * l) = (ω t : ℂ) * S.φ l) :
    let seed : Cosets Γ Q := QuotientGroup.mk (1 : Γ)
    ∃ p : Q, S.φ (S.proj p) ≠ 0 ∧ ∀ t,
      let g₀ := (z t * p).val
      ∃ (u : Q) (a : D.Ω → ℂˣ), u.val = seed.out.val⁻¹ * g₀ ∧
        u.val⁻¹ * (seed.out.val⁻¹ * g₀) ∈ M ∧
        (∀ x, (a x : ℂ) * S.value x u = 1) ∧
        (∀ x, (a x : ℂ) * S.induce x (seed.out.val⁻¹ * g₀) = 1) ∧
        ∀ x, (a x : ℂ)⁻¹ = (S.twist x (S.proj (z t * p)) : ℂ) * (ω t : ℂ) * S.φ (S.proj p) := by
  classical
  intro seed
  obtain ⟨l, hl⟩ := Function.ne_iff.mp S.ne
  obtain ⟨p, rfl⟩ := S.onto l
  change S.φ (S.proj p) ≠ 0 at hl
  refine ⟨p,hl,?_⟩
  intro t g₀
  have hmk : (QuotientGroup.mk seed.out : Cosets Γ Q) = QuotientGroup.mk (1 : Γ) := seed.out_eq
  have hq : seed.out⁻¹ ∈ Q.subgroupOf Γ := by simpa using QuotientGroup.eq.mp hmk
  let δ : Q := ⟨seed.out.val⁻¹,hq⟩
  have hδ : δ.val ∈ Γ := Γ.inv_mem seed.out.property
  let u := δ * (z t * p)
  have hu : u.val = seed.out.val⁻¹ * g₀ := rfl
  have hm : u.val⁻¹ * (seed.out.val⁻¹ * g₀) ∈ M := by rw [← hu, inv_mul_cancel]; exact M.one_mem
  have eq (x : D.Ω) : S.value x u =
      (S.twist x (S.proj (z t * p)) : ℂ) * (ω t : ℂ) * S.φ (S.proj p) := by
    unfold LeviSection.value u
    rw [map_mul S.proj δ, map_mul, S.trivial_left x δ hδ, one_mul, S.left δ hδ,
      map_mul S.proj (z t), central, mul_assoc]
  have nz (x : D.Ω) : S.value x u ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hl
  let a := fun x => (Units.mk0 (S.value x u) (nz x))⁻¹
  have unit (x) : (a x : ℂ) * S.value x u = 1 := inv_mul_cancel₀ (nz x)
  refine ⟨u,a,hu,hm,unit,?_,?_⟩
  · intro x
    have f := S.formula x u _ hm
    rw [mul_inv_cancel_left] at f
    rw [f,unit]
  · intro x
    change (S.value x u)⁻¹⁻¹ = _
    rw [inv_inv, eq]

#print axioms LeviSection.centralSeed
end
end LiuEisenstein
