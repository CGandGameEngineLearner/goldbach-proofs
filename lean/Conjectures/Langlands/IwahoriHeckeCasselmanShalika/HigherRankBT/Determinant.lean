
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Torus



namespace LanglandsGroups.HigherRankBT.BN
noncomputable section
open Matrix Weyl
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] {π : R} {n : ℕ}
theorem torus_det [NeZero n] (u : Rˣ) :
    ∃ v : Fin n → Rˣ, ((Matrix.GeneralLinearGroup.det) (torus F v)).val = (algebraMap R F) u.val := by
  refine ⟨fun j => if j = 0 then u else 1,?_⟩
  change (torus F _).val.det = _
  simp [torus_val,det_diagonal,apply_ite]

variable [IsFractionRing R F] (hp : Irreducible π)

include hp in
/-- All entries, hence the determinant, lie in the valuation ring. -/
theorem good_det {g : (GL (Fin n) F)} (h : Good π g) : ∃ r : R, ((Matrix.GeneralLinearGroup.det) g).val = (algebraMap R F) r := by
  have H (i j : Fin n) : ∃ r : R, g.val i j = (algebraMap R F) r := by
    simpa [Level] using (h i j).mono hp (show 0 ≤ d i j by unfold d; split <;> omega)
  choose f hf using H
  refine ⟨(Matrix.of f).det, ?_⟩
  have eq : g.val = (Matrix.of f).map (algebraMap R F) := by ext i j; exact hf i j
  change g.val.det = _
  rw [eq, RingHom.map_det]
  rfl

theorem iw_det {g : (GL (Fin n) F)} (hg : g ∈ (iw π F n hp)) :
    ∃ u : Rˣ, ((Matrix.GeneralLinearGroup.det) g).val = (algebraMap R F) u.val := by
  obtain ⟨r,hr⟩ := good_det hp hg.1
  obtain ⟨s,hs⟩ := good_det hp hg.2
  have hrs : r * s = 1 := by
    apply IsFractionRing.injective R F
    rw [map_mul, ← hr, ← hs, map_inv, Units.mul_inv, map_one]
  exact ⟨⟨r,s,hrs,(mul_comm _ _).trans hrs⟩,hr⟩

theorem mono_det (w : Extended n) :
    ∃ u : Rˣ, ((Matrix.GeneralLinearGroup.det) ((mono F hp (n := n)) w)).val = (algebraMap R F) π ^ (-(∑ i, weight w i)) * (algebraMap R F) u.val := by
  let A := diagonal (fun i => (algebraMap R F) π ^ (-weight w i))
  have hm : ((mono F hp (n := n)) w).val = A.submatrix id w.right := by
    ext i j
    simp [mono_apply,A,diagonal_apply,back,Equiv.symm_apply_eq]
  have hs (s : Finset (Fin n)) : ∏ i ∈ s, (algebraMap R F) π ^ (-weight w i) = (algebraMap R F) π ^ (-(∑ i ∈ s, weight w i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,neg_add,zpow_add₀ (pi_ne F hp)]
  refine ⟨Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign w.right),?_⟩
  change ((mono F hp (n := n)) w).val.det = _
  rw [hm,det_permute']
  unfold A
  rw [det_diagonal,hs,mul_comm]
  simp

theorem cell_det {g : (GL (Fin n) F)} {w : Extended n} (h : Hecke.Cell (iw π F n hp) (mono F hp (n := n)) w g) :
    ∃ u : Rˣ, ((Matrix.GeneralLinearGroup.det) g).val = (algebraMap R F) π ^ (-(∑ i, weight w i)) * (algebraMap R F) u.val := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  obtain ⟨u,hu⟩ := iw_det hp ha
  obtain ⟨v,hv⟩ := iw_det hp hb
  obtain ⟨t,ht⟩ := mono_det (F := F) hp w
  refine ⟨u*t*v, ?_⟩
  rw [map_mul,map_mul,Units.val_mul,Units.val_mul,hu,hv,ht,Units.val_mul,Units.val_mul,
    map_mul,map_mul]
  ac_rfl

theorem det_one_affine {g : (GL (Fin n) F)} {w : Extended n} (h : Hecke.Cell (iw π F n hp) (mono F hp (n := n)) w g) (hd : (Matrix.GeneralLinearGroup.det) g = 1) :
    w ∈ affine n := by
  obtain ⟨u,hu⟩ := cell_det hp h
  have ht := (level_unit (F := F) hp 0 _ u).mp
    (show Level π 0 ((algebraMap R F) π ^ (-(∑ i, weight w i)) * (algebraMap R F) u.val) by
      rw [← hu,hd]; exact Level.one π)
  have hb := (level_unit (F := F) hp (-(∑ i, weight w i)) 0 1).mp
    (by simpa [hd] using (show Level π (-(∑ i, weight w i)) ((Matrix.GeneralLinearGroup.det) g).val from ⟨u,hu⟩))
  rw [mem_affine]
  omega

theorem correct [NeZero n] {g : (GL (Fin n) F)} (hg : g ∈ (iw π F n hp)) :
    ∃ v : Fin n → Rˣ, (Matrix.GeneralLinearGroup.det) (torus F v) = (Matrix.GeneralLinearGroup.det) g := by
  obtain ⟨u,hu⟩ := iw_det hp hg
  obtain ⟨v,hv⟩ := torus_det (n := n) (F := F) u
  exact ⟨v,Units.ext (hv.trans hu.symm)⟩

end
end LanglandsGroups.HigherRankBT.BN
