import Conjectures.LanglandsBridgesLiu.Assembly.Haar961

open MeasureTheory MeasureTheory.Measure Matrix
open scoped NNReal

namespace LiuGlobalTransfer.MatrixBalance
set_option maxHeartbeats 3000000

section
variable {k : Type} [Field k] {n : ℕ}
variable (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
  (sl : ∀ x : (Matrix.GeneralLinearGroup (Fin n) k), Matrix.GeneralLinearGroup.det x = 1 → x ∈ M)
  (χ : M →* ℝ≥0)

include sl in
private theorem transProduct (p : ℕ) [Fact p.Prime] [CharP k p]
    (L : List (TransvectionStruct (Fin n) k)) :
    ∃ x : M, x.val.val = (L.map TransvectionStruct.toMatrix).prod ∧ χ x = 1 := by
  induction L with
  | nil => exact ⟨1,rfl,map_one χ⟩
  | cons t L ih =>
    obtain ⟨x,hx,ex⟩ := ih
    let a : (Matrix.GeneralLinearGroup (Fin n) k) := ⟨t.toMatrix,t.inv.toMatrix,t.mul_inv,t.inv_mul⟩
    have ha : Matrix.GeneralLinearGroup.det a = 1 := Units.ext t.det
    let y : M := ⟨a,sl a ha⟩
    have hp (m : ℕ) : (y ^ m).val.val = transvection t.i t.j ((m:k) * t.c) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        change (y^m).val.val * transvection t.i t.j t.c = _
        rw [ih,transvection_mul_transvection_same _ _ t.hij,Nat.cast_succ,add_mul,one_mul]
    have ep : y ^ p = 1 := by
      apply Subtype.ext
      apply Units.ext
      change (y ^ p).val.val = 1
      simpa only [CharP.cast_eq_zero k p,zero_mul,transvection_zero] using hp p
    have ey : χ y = 1 := by
      apply (pow_left_inj₀ zero_le zero_le (Fact.out (p := p.Prime)).ne_zero).mp
      rw [← map_pow,ep,map_one,one_pow]
    refine ⟨y*x,?_,by rw [map_mul,ey,ex,one_mul]⟩
    change t.toMatrix * x.val.val = _
    rw [hx]; rfl

-- Adapted from GRPeriods.diag_char in Conjectures.GeneralizedRamanujan.CuspidalPeriodLattice.Bounds.
-- Cyclic shifts can be implemented inside the determinant-one subgroup.
include sl in
private theorem diagonalCharacter (hn : 0 < n)
    (hc : ∀ x : M, x ∈ Subgroup.center M → χ x = 1)
    (D : Fin n → k) (g : M) (hg : g.val.val = diagonal D) : χ g = 1 := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  have hd : IsUnit D := Matrix.isUnit_diagonal.mp (hg ▸ g.val.isUnit)
  let δ := Units.map (Matrix.diagonalRingHom (Fin n) k).toMonoidHom
  let r (σ : Equiv.Perm (Fin n)) : (Fin n → k)ˣ :=
    ⟨D ∘ σ, hd.unit.inv ∘ σ,
      funext fun i => congrFun hd.unit.val_inv (σ i),
      funext fun i => congrFun hd.unit.inv_val (σ i)⟩
  have rot (σ : Equiv.Perm (Fin n)) :
      ∃ h : M, h.val = δ (r σ) ∧ χ h = χ g := by
    let P : (Matrix.GeneralLinearGroup (Fin n) k) :=
      ⟨σ.permMatrix k, (σ⁻¹).permMatrix k,
        by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
        by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
    have inter : δ (r σ) * P = P * g.val := by
      apply Units.ext
      change Matrix.diagonal (D ∘ σ) * σ.permMatrix k = σ.permMatrix k * g.val.val
      rw [hg]
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : σ i = j
      · subst j
        exact mul_comm _ _
      · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hij]
    let u := (GeneralLinearGroup.det P)⁻¹
    let w : (Fin n → k)ˣ :=
      ⟨fun i => if i = 0 then u.val else 1,fun i => if i = 0 then u.inv else 1,
        by ext i; by_cases hi : i = 0 <;> simp [hi],
        by ext i; by_cases hi : i = 0 <;> simp [hi]⟩
    have hw : GeneralLinearGroup.det (δ w) = u := by
      apply Units.ext
      change (diagonal (w.val)).det = u.val
      simp [Matrix.det_diagonal,w]
    let q : M := ⟨δ w * P,sl _ (by rw [map_mul,hw];exact inv_mul_cancel _)⟩
    refine ⟨q*g*q⁻¹,?_,?_⟩
    · change δ w * P * g.val * (δ w * P)⁻¹ = _
      apply mul_inv_eq_iff_eq_mul.mpr
      rw [mul_assoc,←inter,←mul_assoc,←map_mul,mul_comm w,map_mul,mul_assoc]
    · rw [map_mul,map_mul,mul_comm (χ q),mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]
  choose h he hχ using rot
  let T := M.comap δ
  let ρ : T →* M := (δ.comp T.subtype).codRestrict M fun x => x.property
  let t (j : Fin n) : T :=
    ⟨r (Equiv.addRight j),show δ _ ∈ M from (he _ ▸ (h (Equiv.addRight j)).property)⟩
  have key (j) : ρ (t j) = h (Equiv.addRight j) := Subtype.ext (he _).symm
  have prod : (ρ (∏ j, t j)).val =
      Matrix.GeneralLinearGroup.scalar (Fin n) (Matrix.GeneralLinearGroup.det g.val) := by
    change δ (T.subtype (∏ j, t j)) = _
    rw [map_prod]
    apply Units.ext
    change Matrix.diagonal (↑(∏ j : Fin n, r (Equiv.addRight j)) : Fin n → k) =
      Matrix.diagonal (fun _ => g.val.val.det)
    rw [hg, Matrix.det_diagonal, Units.coe_prod]
    apply congrArg Matrix.diagonal
    funext i
    rw [Finset.prod_apply]
    exact Equiv.prod_comp (Equiv.addLeft i) D
  have ec : χ (ρ (∏ j, t j)) = 1 := by
    apply hc
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,prod]
    exact (GeneralLinearGroup.scalar_commute _ _).symm
  have ep : (χ.comp ρ) (∏ j, t j) = 1 := ec
  rw [map_prod] at ep
  simp only [MonoidHom.comp_apply,key,hχ,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ep
  exact (pow_eq_one_iff_of_nonneg (show 0 ≤ χ g from zero_le) hn.ne').mp ep
include sl in
theorem characterTrivial (p : ℕ) [Fact p.Prime] [CharP k p] (hn : 0 < n)
    (hc : ∀ x : M, x ∈ Subgroup.center M → χ x = 1) (g : M) : χ g = 1 := by
  obtain ⟨L,R,D,hd⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal g.val.val
  obtain ⟨x,hx,ex⟩ := transProduct M sl χ p L
  obtain ⟨y,hy,ey⟩ := transProduct M sl χ p R
  have hc' := diagonalCharacter M sl χ hn hc D (x*g*y) (by
    change x.val.val * g.val.val * y.val.val = diagonal D
    rw [hx,hy,hd])
  rwa [map_mul,map_mul,ex,ey,one_mul,mul_one] at hc'

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

include sl in
theorem quotientBalance (p : ℕ) [Fact p.Prime] [CharP k p] (hn : 0 < n)
    (π : M →* H) (surj : Function.Surjective π) (U : Subgroup H)
    (ho : IsOpen (U : Set H)) (hc : IsCompact (U : Set H)) (g : H) :
    (U.map (MulAut.conj g).toMonoidHom).relIndex U =
    (U.map (MulAut.conj g⁻¹).toMonoidHom).relIndex U := by
  classical
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : LocallyCompactSpace H :=
    hc.locallyCompactSpace_of_mem_nhds_of_group (ho.mem_nhds U.one_mem)
  let μ : Measure H := haar
  let ψ : M →* ℝ≥0 := modularCharacter.comp π
  have hm : modularCharacterFun g = 1 := by
    obtain ⟨x,rfl⟩ := surj g
    change ψ x = 1
    apply characterTrivial M sl ψ p hn
    intro z hz
    have comm : (· * π z) = (π z * ·) := by
      funext t
      obtain ⟨u,rfl⟩ := surj t
      rw [←map_mul,←map_mul,Subgroup.mem_center_iff.mp hz u]
    change modularCharacterFun (π z) = 1
    have ev : μ.map (· * π z) = μ := by rw [comm,IsMulLeftInvariant.map_mul_left_eq_self]
    have eq (ν : Measure H) [ν.IsHaarMeasure] (e : ν = μ) : haarScalarFactor ν μ = 1 := by
      subst ν
      exact haarScalarFactor_self _
    exact (modularCharacterFun_eq_haarScalarFactor μ _).trans (eq _ ev)
  apply (balancedIndex_iff μ U ho hc g).mpr
  have : (μ.map (· * g)).Regular := Regular.map (Homeomorph.mulRight g)
  have eq := isMulLeftInvariant_eq_smul_of_regular (μ.map (· * g)) μ
  rw [← modularCharacterFun_eq_haarScalarFactor μ,hm,one_smul] at eq
  rw [eq]

include sl in
theorem subgroupBalance [TopologicalSpace M] [IsTopologicalGroup M]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hn : 0 < n)
    (U : Subgroup M) (ho : IsOpen (U : Set M)) (hc : IsCompact (U : Set M)) (g : M) :
    (U.map (MulAut.conj g).toMonoidHom).relIndex U =
    (U.map (MulAut.conj g⁻¹).toMonoidHom).relIndex U :=
  quotientBalance M sl p hn (MonoidHom.id M) (fun y => ⟨y,rfl⟩) U ho hc g

theorem generalLinearBalance [TopologicalSpace (Matrix.GeneralLinearGroup (Fin n) k)]
    [IsTopologicalGroup (Matrix.GeneralLinearGroup (Fin n) k)]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hn : 0 < n)
    (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
    (ho : IsOpen (U : Set (Matrix.GeneralLinearGroup (Fin n) k))) (hc : IsCompact (U : Set (Matrix.GeneralLinearGroup (Fin n) k)))
    (g : Matrix.GeneralLinearGroup (Fin n) k) :
    (U.map (MulAut.conj g).toMonoidHom).relIndex U =
    (U.map (MulAut.conj g⁻¹).toMonoidHom).relIndex U :=
  quotientBalance (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
    (fun _ _ => Subgroup.mem_top _) p hn (Subgroup.subtype ⊤)
    (fun y => ⟨⟨y, Subgroup.mem_top _⟩,rfl⟩) U ho hc g

end

#print axioms subgroupBalance
#print axioms generalLinearBalance
#print axioms characterTrivial
#print axioms quotientBalance
end LiuGlobalTransfer.MatrixBalance
