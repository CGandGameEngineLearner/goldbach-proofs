import Mathlib

namespace PT
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
variable {k Γ : Type} [Field k] [Group Γ] {n : ℕ} [NeZero n]
abbrev proj (k : Type) [Field k] (n : ℕ) := QuotientGroup.mk' (Subgroup.center (Mat k n)ˣ)
abbrev Cent (ρ : Γ →* (Mat k n)ˣ) := Subgroup.centralizer (Set.range ((proj k n).comp ρ))
def Inter (ρ : Γ →* (Mat k n)ˣ) (T : (Mat k n)ˣ) (χ : Γ →* kˣ) : Prop :=
  ∀ g, T.val * (ρ g).val = (χ g : k) • ((ρ g).val * T.val)

theorem peq (A B : (Mat k n)ˣ) :
    proj k n A = proj k n B ↔ ∃ u : kˣ, A.val = (u : k) • B.val := by
  rw [eq_comm]
  change Matrix.ProjGenLinGroup.mk B = Matrix.ProjGenLinGroup.mk A ↔ _
  rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  apply exists_congr
  intro u
  rw [Units.ext_iff,Units.val_mul,Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply,← Matrix.smul_eq_mul_diagonal,eq_comm]

variable (ρ : Γ →* (Mat k n)ˣ)

theorem uniq {T : (Mat k n)ˣ} {χ η : Γ →* kˣ}
    (h : Inter ρ T χ) (e : Inter ρ T η) : χ = η := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  exact smul_left_injective k ((ρ g).isUnit.mul T.isUnit).ne_zero
    ((h g).symm.trans (e g))

theorem transfer {T S : (Mat k n)ˣ} {χ : Γ →* kˣ}
    (e : proj k n T = proj k n S) (h : Inter ρ S χ) : Inter ρ T χ := by
  obtain ⟨u,hu⟩ := (peq _ _).mp e
  intro g
  rw [hu,smul_mul_assoc,mul_smul_comm,h,smul_comm]

theorem zmem (T : (Mat k n)ˣ) : proj k n T ∈ Cent ρ ↔ ∃ χ, Inter ρ T χ := by
  constructor
  · intro h
    have e (g : Γ) : proj k n (T * ρ g) = proj k n (ρ g * T) := by
      rw [map_mul,map_mul]
      exact (Subgroup.mem_centralizer_iff.mp h _ ⟨g,rfl⟩).symm
    choose t ht using fun g => (peq _ _).mp (e g)
    simp only [Units.val_mul] at ht
    have tm (g j : Γ) : t (g*j) = t g * t j := by
      apply Units.ext
      apply smul_left_injective k ((ρ (g*j)).isUnit.mul T.isUnit).ne_zero
      dsimp only
      rw [← ht, map_mul, Units.val_mul, ← mul_assoc, ht, smul_mul_assoc,
        mul_assoc,ht, mul_smul_comm,smul_smul,Units.val_mul,mul_assoc]
    exact ⟨MonoidHom.mk' t tm,ht⟩
  · rintro ⟨χ,hχ⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g,rfl⟩
    have he : proj k n (T * ρ g) = proj k n (ρ g * T) := (peq _ _).mpr ⟨χ g,hχ g⟩
    rw [map_mul,map_mul] at he
    exact he.symm

theorem interMul {T S : (Mat k n)ˣ} {χ η : Γ →* kˣ}
    (h : Inter ρ T χ) (e : Inter ρ S η) : Inter ρ (T*S) (χ*η) := by
  intro g
  rw [Units.val_mul,mul_assoc,e,mul_smul_comm,← mul_assoc,h,smul_mul_assoc,
    smul_smul,mul_assoc,MonoidHom.mul_apply,Units.val_mul,mul_comm (η g : k)]

set_option maxHeartbeats 400000 in
theorem identify
    (hscalar : ∀ T : Mat k n, (∀ g, T * (ρ g).val = (ρ g).val * T) →
      ∃ c : k, T = c • (1 : Mat k n)) :
    ∃ Φ : Cent ρ →* (Γ →* kˣ), Function.Injective Φ ∧
      Set.range Φ = {χ | ∃ T, Inter ρ T χ} ∧
      (∀ z : Cent ρ, ∀ T, proj k n T = z.val → Inter ρ T (Φ z)) := by
  classical
  choose R hR using fun z : Cent ρ => QuotientGroup.mk'_surjective
    (Subgroup.center (Mat k n)ˣ) z.val
  choose f hf using fun z => (zmem ρ (R z)).mp (by rw [hR]; exact z.property)
  have ht (z : Cent ρ) (T) (h : proj k n T = z.val) : Inter ρ T (f z) :=
    transfer ρ (h.trans (hR z).symm) (hf z)
  have fm (z w : Cent ρ) : f (z*w) = f z * f w := by
    exact uniq ρ (ht _ (R z * R w) (by rw [map_mul,hR,hR]; rfl)) (interMul ρ (hf z) (hf w))
  let Φ := MonoidHom.mk' f fm
  refine ⟨Φ,?_,?_,ht⟩
  · apply (MonoidHom.ker_eq_bot_iff Φ).mp
    apply eq_bot_iff.mpr
    intro z hz
    have ez : f z = 1 := hz
    obtain ⟨c,hc⟩ := hscalar (R z).val (fun g => by simpa [ez] using hf z g)
    have hne : c ≠ 0 := by
      intro h0
      exact (R z).isUnit.ne_zero (by rw [hc,h0,zero_smul])
    have ee : proj k n (R z) = proj k n 1 := (peq _ _).mpr ⟨Units.mk0 c hne,hc⟩
    rw [hR,map_one] at ee
    exact Subtype.ext ee
  · ext χ
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨R z,hf z⟩
    · rintro ⟨T,hT⟩
      let z : Cent ρ := ⟨proj k n T,(zmem ρ T).mpr ⟨χ,hT⟩⟩
      exact ⟨z,uniq ρ (ht z T rfl) hT⟩
end PT
