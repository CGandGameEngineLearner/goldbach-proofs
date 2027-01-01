import Mathlib
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.RedSS
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Schur
import Conjectures.LanglandsBridges.TypeAProjectiveCommutant

namespace PT
open UPEC

private theorem ss_of_ad {k Γ : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Group Γ] {n : ℕ} (e : Fin (n*n) ≃ Fin n × Fin n)
    (r : Γ →* Mat k n)
    (A : Γ → Mat k (n*n))
    (hA : ∀ g i j, A g i j = r g (e i).1 (e j).1 * r g⁻¹ (e j).2 (e i).2)
    (hred : ∀ N : Submonoid (Mat k (n*n)),
      (∀ U ∈ N, U⁻¹ ∈ N ∧ (U - 1) ^ (n*n) = 0 ∧
        ∀ p : MvPolynomial (Fin (n*n) × Fin (n*n)) k,
          (∀ g, MvPolynomial.eval (fun ij => A g ij.1 ij.2) p = 0) →
          MvPolynomial.eval (fun ij => U ij.1 ij.2) p = 0) →
      (∀ U ∈ N, ∀ g, A g * U * A g⁻¹ ∈ N) → ∀ U ∈ N, U = 1) :
    SS r := by
  let f : Mat k n ≃ₗ[k] Vec k (n*n) :=
    { toFun := fun M i => M (e i).1 (e i).2
      invFun := fun v => Matrix.of fun i j => v (e.symm (i,j))
      left_inv := by
        intro M
        ext i j
        simp
      right_inv := by
        intro v
        funext i
        simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let E : Module.End k (Vec k n) ≃ₗ[k] Vec k (n*n) := LinearMap.toMatrix'.trans f
  let τ := (matRep r).linHom (matRep r)
  have ht (g : Γ) (T : Module.End k (Vec k n)) :
      E (τ g T) = (A g).mulVec (E T) := by
    let B := LinearMap.toMatrix' T
    have hb : LinearMap.toMatrix' (τ g T) = r g * (B * r g⁻¹) := by
      change LinearMap.toMatrix'
        ((Matrix.toLin' (r g)).comp (T.comp (Matrix.toLin' (r g⁻¹)))) = _
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
        LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
    funext i
    change LinearMap.toMatrix' (τ g T) (e i).1 (e i).2 =
      ∑ j, A g i j * B (e j).1 (e j).2
    rw [hb]
    simp only [hA]
    rw [e.sum_comp (fun p => r g (e i).1 p.1 * r g⁻¹ p.2 (e i).2 * B p.1 p.2),
      Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  let R : Γ →* Mat k (n*n) :=
    { toFun := A
      map_one' := by
        apply Matrix.ext_iff_mulVec.mpr
        intro y
        obtain ⟨x,rfl⟩ := E.surjective y
        rw [← ht, map_one, Matrix.one_mulVec]
        rfl
      map_mul' := by
        intro g h
        apply Matrix.ext_iff_mulVec.mpr
        intro y
        obtain ⟨x,rfl⟩ := E.surjective y
        rw [← Matrix.mulVec_mulVec, ← ht, ← ht, ← ht, map_mul]
        rfl }
  have hs : SS R := ss_of_red R hred
  apply ss_of_fixed_lift
  intro τ' W hW v hv
  let L := W.map E.toLinearMap
  have hL : Stable R L := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨τ g x,hW g x hx, ht g x⟩
  obtain ⟨C,hC,hLC⟩ := hs L hL
  have hv' : E v ∈ L ⊔ C := by rw [hLC.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hv'
  obtain ⟨t,rfl⟩ := E.surjective b
  have htv : t - v ∈ W := by
    have h : E (t - v) ∈ L := by
      rw [map_sub, ← he, add_comm a, sub_add_cancel_left]
      exact L.neg_mem ha
    obtain ⟨x,hx,h⟩ := h
    have hx' : x = t - v := E.injective h
    exact hx' ▸ hx
  refine ⟨t,htv,?_⟩
  intro g
  have hsub : τ g t - t ∈ W := by
    have h := W.sub_mem (W.add_mem (hW g _ htv) (hv g)) htv
    rw [map_sub] at h
    change τ g t - τ g v + (τ g v - v) - (t - v) ∈ W at h
    convert h using 1
    abel
  apply E.injective
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp hLC.disjoint)
  · exact ⟨_,hsub,map_sub E _ _⟩
  · change E (τ g t) - E t ∈ C
    rw [ht]
    exact C.sub_mem (hC g _ hb) hb

theorem irred : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [IsAlgClosed k] [CharZero k]
      [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (n : ℕ),
    let I := Fin n
    let J := Fin (n*n)
    let M := Matrix I I k
    let D := Matrix J J k
    ∀ (e : J ≃ I × I) (ρ : Γ →* Mˣ),
    let pr := QuotientGroup.mk' (Subgroup.center Mˣ)
    let δ := pr.comp ρ
    let Z := Subgroup.centralizer (Set.range δ)
    let A := fun g : Γ => Matrix.of fun i j : J =>
      (ρ g).val (e i).1 (e j).1 * (ρ g⁻¹).val (e j).2 (e i).2
    let red := ∀ N : Submonoid D,
      (∀ U ∈ N, U⁻¹ ∈ N ∧ (U - 1) ^ (n*n) = 0 ∧
        ∀ p : MvPolynomial (J × J) k,
          (∀ g, MvPolynomial.eval (fun ij => A g ij.1 ij.2) p = 0) →
          MvPolynomial.eval (fun ij => U ij.1 ij.2) p = 0) →
      (∀ U ∈ N, ∀ g, A g * U * A g⁻¹ ∈ N) → ∀ U ∈ N, U = 1
    let intertwines := fun (T : Mˣ) (χ : Γ →* kˣ) =>
      ∀ g, T.val * (ρ g).val = (χ g : k) • ((ρ g).val * T.val)
    let twists := {χ : Γ →* kˣ | ∃ T : Mˣ, intertwines T χ}
    2 ≤ n → Continuous (fun g => (ρ g).val) → red → Finite Z →
    (∀ W : Submodule k (I → k),
      (∀ g x, x ∈ W → (ρ g).val.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ T : M, (∀ g, T * (ρ g).val = (ρ g).val * T) → ∃ c : k, T = c • (1 : M))) := by
  classical
  intro k Γ _ _ _ _ _ _ _ _ _ n I J M D e ρ pr δ Z A red intertwines twists hn _ hred hZ
  let r : Γ →* Mat k n := (Units.coeHom M).comp ρ
  have hs : SS r := ss_of_ad e r A (fun _ _ _ => rfl) hred
  let F : M ≃ₐ[k] Module.End k (I → k) := Matrix.toLinAlgEquiv'
  choose T hT using fun z : Z => (show ∃ u : Mˣ, pr u = z.val from
    QuotientGroup.mk'_surjective (Subgroup.center Mˣ) z.val)
  let S := fun z : Z => F (T z).val
  have irr : Irr r := by
    apply Conjectures.LanglandsBridges.TypeAProjectiveCommutant k Γ (I → k) (matRep r) hs
    refine ⟨(Set.finite_range S).toFinset,?_⟩
    intro B hB hCom
    obtain ⟨u,hu⟩ := hB.map F.symm
    have hFu : F u.val = B := by rw [hu, F.apply_symm_apply]
    have hz : pr u ∈ Z := by
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨g,rfl⟩
      change pr (ρ g) * pr u = pr u * pr (ρ g)
      rw [← map_mul, ← map_mul]
      apply congrArg pr
      apply Units.ext
      change r g * u.val = u.val * r g
      apply F.injective
      rw [map_mul,map_mul,hFu]
      exact (hCom g).eq.symm
    let z : Z := ⟨pr u,hz⟩
    have eq : Matrix.ProjGenLinGroup.mk (T z) = Matrix.ProjGenLinGroup.mk u := hT z
    obtain ⟨c,hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp eq
    rw [Units.ext_iff,Units.val_mul,Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply,← Matrix.smul_eq_mul_diagonal] at hc
    refine ⟨S z,(Set.finite_range S).mem_toFinset.mpr ⟨z,rfl⟩,c,?_⟩
    rw [← hFu,← hc,map_smul]
  exact ⟨irr,fun T h => UPEC.hom_scalar irr (UPEC.mem_homSpace.mpr (fun g => (h g).symm))⟩

end PT
