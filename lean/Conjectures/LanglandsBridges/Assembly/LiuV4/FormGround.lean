import Conjectures.LanglandsBridges.Assembly.LiuV4.FormLocal
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension
set_option maxHeartbeats 5000000
variable {F E I J : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
  {σ : G F →* Equiv.Perm J} {d : G F → U J (B F)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U J (B F))}
  {S : Set (MvPolynomial (ICv.Z J) ℤ)}

theorem liftsOfTwist (t : H ≃* Q)
    (eq : ∀ g : G F, ∀ x : H, ∃ y : H, (∀ i j, y.val.val i j = g (x.val.val i j)) ∧
      (t y).val.val = tw d σ g (t x).val.val) (g : G F) :
    Lifts t g.toRingHom (σ g) (d g) := by
  intro y
  obtain ⟨x,hx,_⟩ := eq g⁻¹ y
  have hy : y.val = ICv.mp g.toRingHom x.val := by
    apply Units.ext
    ext i j
    change _ = g (x.val.val i j)
    rw [hx]
    exact (g.apply_symm_apply _).symm
  obtain ⟨z,hz,ht⟩ := eq g x
  have zy : z = y := Subtype.ext ((Units.ext (Matrix.ext hz)).trans hy.symm)
  subst z
  refine ⟨x,hy,Units.ext ?_⟩
  ext i j
  change ((d g).inv * (t y).val.val * (d g).val) (σ g i) (σ g j) = _
  rw [ht,tw,twist_eq,← mul_assoc,← mul_assoc,Units.inv_val,one_mul,mul_assoc,Units.inv_val,mul_one]
  simp only [Matrix.of_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
  rfl

theorem pointGood (ι : B F →+* E) (hq : ∀ x, x ∈ Q ↔ ICv.good S x) (x : U J E) :
    Point ι Q x ↔ ICv.good S x := by
  let := ι.toAlgebra
  constructor
  · intro h p hp
    have hh : MvPolynomial.map (algebraMap ℤ (B F)) p ∈ EnvB.vanI (pts Q) := by
      apply memI.mpr
      intro y hy
      rw [MvPolynomial.aeval_map_algebraMap]
      exact (hq y).mp hy p hp
    have hx : MvPolynomial.aeval (ICv.coord x) (MvPolynomial.map (algebraMap ℤ (B F)) p) = 0 :=
      h _ (memI.mp hh)
    rw [MvPolynomial.aeval_map_algebraMap] at hx
    exact hx
  · intro h p hp
    exact vanE hq x h p (memI.mpr hp)

variable [TopologicalSpace E] [IsTopologicalDivisionRing E]
def localGroup (e : B F →+* E) (cl : ClosedModel H) : Subgroup (U I E) where
  carrier := {x | Point e H x ∧ ∀ z, ICv.coord x z ∈ ground e}
  one_mem' := by
    refine ⟨(group e cl).one_mem,?_⟩
    rintro ⟨s,i,j⟩
    cases s <;> change (1 : M I E) i j ∈ ground e <;> simp [Matrix.one_apply,apply_ite]
  inv_mem' := by
    rintro x ⟨hx,h⟩
    refine ⟨(group e cl).inv_mem hx,?_⟩
    rintro ⟨s,i,j⟩
    cases s
    · exact h (true,i,j)
    · exact h (false,i,j)
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    refine ⟨(group e cl).mul_mem hx hy,?_⟩
    rintro ⟨s,i,j⟩
    cases s
    · change (y.inv * x.inv) i j ∈ ground e
      rw [Matrix.mul_apply]
      exact sum_mem fun t _ => mul_mem (k (false,i,t)) (h (false,t,j))
    · change (x.val * y.val) i j ∈ ground e
      rw [Matrix.mul_apply]
      exact sum_mem fun t _ => mul_mem (h (true,i,t)) (k (true,t,j))
end LiuGlobalTransfer.Form
