import Conjectures.LanglandsBridges.Assembly.LiuV4.ModelQS
namespace LiuGlobalTransfer.Extension
set_option maxHeartbeats 6000000
variable {X Y : Type} [Group X] [Group Y]
def LevelOrbit (good : X → Prop) (A : Subgroup X) (K J : Subgroup A) :=
  ∃ a, good a ∧ (∀ x, x ∈ A ↔ a*x*a⁻¹ ∈ A) ∧
    ∀ x : A, x ∈ J ↔ a*x.val*a⁻¹ ∈ K.map A.subtype

theorem levelMap {P A : Subgroup X} {R D : Subgroup Y}
    (w : P ≃* R) (u : A ≃* D) (ha : A ≤ P) (hd : D ≤ R)
    (hu : ∀ (x : A) (v : P), x.val = v.val → (u x).val = (w v).val)
    {K J : Subgroup A} {L N : Subgroup D}
    (hk : ∀ x, x ∈ K ↔ u x ∈ L) (hj : ∀ x, x ∈ J ↔ u x ∈ N)
    (h : LevelOrbit (· ∈ P) A K J) : LevelOrbit (· ∈ R) D L N := by
  obtain ⟨a,ha',hc,hj'⟩ := h
  let b : P := ⟨a,ha'⟩
  have mem (v : P) : v.val ∈ A ↔ (w v).val ∈ D := by
    constructor
    · intro hv
      rw [← hu ⟨v.val,hv⟩ v rfl]
      exact (u _).property
    · intro hv
      obtain ⟨x,hx⟩ := u.surjective ⟨(w v).val,hv⟩
      let z : P := ⟨x.val,ha x.property⟩
      have eq : v = z := w.injective (Subtype.ext (by rw [←hu x z rfl,hx]))
      rw [eq]
      exact x.property
  refine ⟨(w b).val,(w b).property,?_,?_⟩
  · intro y
    by_cases hy : y ∈ R
    · obtain ⟨v,hv⟩ := w.surjective ⟨y,hy⟩
      have he := mem (b*v*b⁻¹)
      rw [map_mul,map_mul,map_inv,hv] at he
      have hm := mem v
      rw [hv] at hm
      exact hm.symm.trans ((hc v.val).trans he)
    · refine ⟨fun h => (hy (hd h)).elim,fun h => ?_⟩
      have ht := R.mul_mem (R.mul_mem (R.inv_mem (w b).property) (hd h)) (w b).property
      exact (hy (by simpa [mul_assoc] using ht)).elim
  · intro y
    obtain ⟨x,rfl⟩ := u.surjective y
    let z : P := ⟨x.val,ha x.property⟩
    let v : A := ⟨a*x.val*a⁻¹,(hc _).mp x.property⟩
    have he : (u v).val = (w b).val * (u x).val * (w b).val⁻¹ := by
      rw [hu v (b*z*b⁻¹) rfl,hu x z rfl,map_mul,map_mul,map_inv]
      rfl
    rw [←hj,hj',←he]
    have mapmem {Z : Type} [Group Z] {C : Subgroup Z} (M : Subgroup C) (x : C) :
        x.val ∈ M.map C.subtype ↔ x ∈ M := by
      exact ⟨fun ⟨y,hy,eq⟩ => (show y=x from Subtype.ext eq) ▸ hy,fun h => ⟨x,h,rfl⟩⟩
    exact (mapmem K v).trans ((hk v).trans (mapmem L (u v)).symm)
#print axioms levelMap
end LiuGlobalTransfer.Extension
