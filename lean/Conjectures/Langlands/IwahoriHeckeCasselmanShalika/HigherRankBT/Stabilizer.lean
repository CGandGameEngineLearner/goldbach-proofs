
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Diagonal



namespace LanglandsGroups.HigherRankBT.Building
noncomputable section
open Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π)

/-- Full pointwise lattice stabilizer of the selected indices in one period. -/
def faceFix (hp : Irreducible π) (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (J : Set (Fin n)) : Subgroup (G n F) where
  carrier := {a | ∀ k ∈ J, chain hp a k.val = chain hp (1 : G n F) k.val}
  one_mem' := by intro k _; rfl
  mul_mem' := by
    intro a b ha hb k hk
    have h := hb k hk
    rw [chain,chain,one_mul] at h
    rw [← ha k hk,chain,chain,mul_assoc,lattice_left_eq]
    exact h
  inv_mem' := by
    intro a ha k hk
    rw [chain,chain,one_mul,← lattice_left_eq a,mul_inv_cancel_left]
    have h := ha k hk
    rw [chain,chain,one_mul] at h
    exact h.symm

/-- The integral parahoric for J. Pullback adds the ambient standard lattice
condition, redundant when J contains 0. -/
def parahoric (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (J : Set (Fin n)) : Subgroup (G n R) :=
  (faceFix hp F J).comap (embed F)

theorem mem_parahoric (J : Set (Fin n)) (u : G n R) :
    u ∈ parahoric F hp J ↔ ∀ k ∈ J, chain hp (embed F u) k.val = chain hp (1 : G n F) k.val :=
  Iff.rfl

theorem faceFix_eq_map [NeZero n] (J : Set (Fin n)) (hJ : 0 ∈ J) :
    faceFix hp F J = (parahoric F hp J).map (embed F) := by
  ext a
  constructor
  · intro h
    have h0 : chain hp a 0 = chain hp (1 : G n F) 0 := h 0 hJ
    rw [chain_start, chain_start,lattice_eq] at h0
    obtain ⟨u,hu⟩ := h0
    rw [one_mul] at hu
    subst a
    exact ⟨u,h,rfl⟩
  · rintro ⟨u,h,rfl⟩
    exact h

theorem faceFix_criterion (J : Set (Fin n)) (a : G n F) :
    a ∈ faceFix hp F J ↔
      ∀ k ∈ J, ∀ b ∈ ({a,a⁻¹} : Set (G n F)), ∀ i j,
        ∃ r : R, b.val i j = (algebraMap R F) π ^ (cut k.val i - cut k.val j) * (algebraMap R F) r := by
  constructor
  · intro h k hk b hb
    have hb' : b ∈ faceFix hp F J := by
      rcases hb with rfl|hb
      · exact h
      · rw [Set.mem_singleton_iff] at hb
        rw [hb]
        exact (faceFix hp F J).inv_mem h
    apply (diag_inclusion hp _ _ _).mp
    have e := hb' k hk
    rw [chain,chain,one_mul] at e
    exact e.le
  · intro h k hk
    rw [chain,chain,one_mul]
    refine le_antisymm ((diag_inclusion hp _ _ _).mpr (h k hk _ (by simp))) ?_
    rw [← lattice_left a⁻¹,inv_mul_cancel_left]
    exact (diag_inclusion hp _ _ _).mpr (h k hk _ (by simp))

theorem faceFix_smul (J : Set (Fin n)) {a : G n F} (ha : a ∈ faceFix hp F J)
    (k : Fin n) (hk : k ∈ J) :
    a • coordinates F hp (1 : G n F) (cut k.val) = coordinates F hp (1 : G n F) (cut k.val) := by
  rw [coordinates,one_mul,point_smul,point_eq_iff_homothetic]
  have e := ha k hk
  rw [chain,chain,one_mul] at e
  exact ⟨1, by rw [one_smul,e]⟩
variable [IsDomain R] [IsDiscreteValuationRing R] in
include hp in
theorem unit_power (c : Fˣ) : ∃ (b : ℤ) (u : Rˣ),
    c = uniform F hp ^ b * Units.map ((algebraMap R F)).toMonoidHom u := by
  obtain ⟨x,y,hy,e⟩ := IsFractionRing.div_surjective R c.val
  have hx : x ≠ 0 := by
    intro h
    exact c.ne_zero (by rw [← e,h,map_zero,zero_div])
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hp
  obtain ⟨l,v,hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hy) hp
  refine ⟨(m : ℤ) - l,u / v,Units.ext ?_⟩
  rw [← e,hu,hv,zpow_sub,zpow_natCast,zpow_natCast,map_div]
  rw [map_mul, map_mul, map_pow, map_pow, mul_div_mul_comm, mul_comm, Units.val_mul,
    ← div_eq_mul_inv, Units.val_div_eq_div_val, Units.val_div_eq_div_val]
  rfl

omit [IsFractionRing R F] in
theorem embed_central (u : Rˣ) :
    embed F (GeneralLinearGroup.scalar (Fin n) u) = central (Units.map ((algebraMap R F)).toMonoidHom u) := by
  apply Units.ext
  change (diagonal fun _ : Fin n => u.val).map (algebraMap R F) = diagonal (fun _ => (algebraMap R F) u.val)
  ext i j
  by_cases h : i = j <;> simp [h]


variable [IsDomain R] [IsDiscreteValuationRing R]

include hp in
theorem point_eq_period (a b : G n F) :
    point R a = point R b ↔ ∃ k : ℤ, lattice R b = uniform F hp ^ k • lattice R a := by
  constructor
  · intro e
    obtain ⟨c,h⟩ := (point_eq_iff_homothetic a b).mp e
    obtain ⟨k,u,hc⟩ := unit_power hp c
    refine ⟨k,?_⟩
    rw [h,hc,←lattice_scale,map_mul,mul_assoc,central_comm (Units.map _ _),
      ← embed_central,← mul_assoc,lattice_change,lattice_scale]
  · rintro ⟨k,e⟩
    exact (point_eq_iff_homothetic _ _).mpr ⟨_,e⟩

end
end LanglandsGroups.HigherRankBT.Building

