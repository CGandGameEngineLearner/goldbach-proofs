import DistinctReps
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
open scoped Classical
noncomputable section
variable {A : Type} [Group A] (Γ Ξ K L : Subgroup A) {d : ℕ} (t : Fin d → A)

def cellStab := (Γ ⊔ Ξ) ⊓ K

theorem cell_stab_rep (hz : Ξ ≤ Subgroup.center A) (hl : L ≤ K)
    (g : A) (hg : g ∈ K) :
    cell Γ Ξ L 1 g ↔ ∃ a : cellStab Γ Ξ K, g⁻¹*a.val ∈ L := by
  let : Ξ.Normal := Subgroup.normal_of_le_center hz
  constructor
  · rintro ⟨a,ha,b,hb,u,hu,e⟩
    rw [mul_one] at e
    have hk : a*b ∈ K := by
      simpa [e,mul_assoc] using K.mul_mem hg (K.inv_mem (hl hu))
    refine ⟨⟨a*b,Subgroup.mul_mem_sup ha hb,hk⟩,?_⟩
    change g⁻¹*(a*b) ∈ L
    simpa [e,mul_assoc] using L.inv_mem hu
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,c,hc,e⟩ := Subgroup.mem_sup_of_normal_right.mp a.property.1
    exact ⟨b,hb,c,hc,_,L.inv_mem ha,by simp [e]⟩

theorem rep_relation (hi : ∀ i j, (t i)⁻¹*t j ∈ L → i = j)
    (i j : Fin d) (a b : A) (ha : (t i)⁻¹*a ∈ L) (hb : (t j)⁻¹*b ∈ L) :
    i = j ↔ a⁻¹*b ∈ L := by
  constructor
  · rintro rfl
    simpa [mul_assoc] using L.mul_mem (L.inv_mem ha) hb
  · intro h
    apply hi
    simpa [mul_assoc] using L.mul_mem (L.mul_mem ha h) (L.inv_mem hb)
