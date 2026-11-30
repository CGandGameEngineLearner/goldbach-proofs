import Lib.General.Geometry.ProjectiveSpace

/-! # Comparing a pulled-back section to a tensor power on the generic fibre

An isomorphism of line bundles is a frame on their common refinement. Comparing
its values in two charts gives a single rational scalar, independent of both frames.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace New.WeakNeron.TorsionDegree

/-- On the double cover `Wᵢ ∩ f⁻¹Wⱼ` the comparison has regular local coefficients.
At a given field point their values compare the pulled section with the fixed power
by the same nonzero scalar in every frame. -/
theorem exists_power_comparison {X : Scheme.{0}} {E : Type} [Field E]
    (p : Spec (.of E) ⟶ X) (f : X ⟶ X) {ι : Type} (L : LineBundle X ι)
    (q : ℕ) (hq : (L.pow q).picClass = (L.pull f).picClass) {s : ι → PointFn X}
    (hs : L.IsSection s) (hp : ∀ i, LandsIn p (L.opens i) → s i _ p ≠ 0)
    (hf : ∀ j, LandsIn (p ≫ f) (L.opens j) → s j _ (p ≫ f) ≠ 0) :
    ∃ (x : E) (F : ι → ι → PointFn X), x ≠ 0 ∧
      (∀ i j, (F i j).IsRegularOn (L.opens i ⊓ f ⁻¹ᵁ L.opens j)) ∧
      ∀ i j, LandsIn p (L.opens i) → LandsIn (p ≫ f) (L.opens j) →
        F i j _ p * s j _ (p ≫ f) = s i _ p ^ q * x := by
  classical
  obtain ⟨v,hv⟩ := LineBundle.picClass_eq_iff.mp hq
  let D := (L.pow q).mul (L.pull f).inv
  let ij (i j : ι) : (Fin q → ι) × ι := (fun _ ↦ i,j)
  have hle (i j : ι) : L.opens i ⊓ f ⁻¹ᵁ L.opens j ≤ D.opens (ij i j) :=
    le_inf (le_iInf fun _ ↦ inf_le_left) inf_le_right
  have hpair (i j : ι) (hi : LandsIn p (L.opens i)) (hj : LandsIn (p ≫ f) (L.opens j)) :
      LandsIn p (D.opens (ij i j)) := (landsIn_inf.mpr ⟨hi,landsIn_preimage.mpr hj⟩).mono (hle i j)
  obtain ⟨a,ha⟩ := L.exists_landsIn p
  obtain ⟨b,hb⟩ := L.exists_landsIn (p ≫ f)
  let x := v (ij a b) _ p * s b _ (p ≫ f) / s a _ p ^ q
  refine ⟨x,fun i j ↦ v (ij i j),div_ne_zero (mul_ne_zero (hv.2 _ _ _ (hpair _ _ ha hb)).ne_zero
    (hf b hb)) (pow_ne_zero _ (hp a ha)), fun i j ↦ (hv.1.1 _).mono (hle i j), ?_⟩
  intro i j hi hj
  have e := hv.1.2 _ _ _ p (hpair i j hi hj) (hpair a b ha hb)
  change v (ij i j) _ p = (D.transition (ij i j) (ij a b) _ p) * v (ij a b) _ p at e
  have ht : D.transition (ij i j) (ij a b) _ p =
      (L.transition i a _ p)^q * L.transition b j _ (p ≫ f) := by
    simp [D,ij,LineBundle.pow,LineBundle.inv,PointFn.pull]
  rw [ht] at e
  change v (ij i j) _ p * s j _ (p ≫ f) = _ * (v (ij a b) _ p * s b _ (p ≫ f) / s a _ p ^ q)
  rw [e,hs.2 i a _ p hi ha,hs.2 b j _ (p ≫ f) hb hj,mul_pow]
  field_simp [hp a ha]

end New.WeakNeron.TorsionDegree
