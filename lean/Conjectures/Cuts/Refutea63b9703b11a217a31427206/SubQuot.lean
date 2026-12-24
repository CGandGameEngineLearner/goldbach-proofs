import Mathlib
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.Model

noncomputable section

namespace Conjectures.Cuts.Refutea63b9703b11a217a31427206

open scoped BigOperators
open Classical
open El

/-!
Homogeneous subspaces, finite-dimensionality, subobject/quotient constructions,
and tensor product dimension for the F2[x]/(x^2) graded module model.
-/

namespace El

theorem finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

theorem opT_sq (A : Obj) (x : El) : opT A (opT A x) = 0 := by
  have hbasis : ∀ i ∈ A.basis, opT A (opT A (basisVec A i)) = 0 := by
    intro i hi
    rw [opT_basisVec A hi, map_sum]
    have hsmul : ∀ j ∈ A.basis, opT A (A.act j i • basisVec A j) =
        A.act j i • ∑ k ∈ A.basis, A.act k j • basisVec A k := by
      intro j hj
      have hs : opT A (A.act j i • basisVec A j) = A.act j i • opT A (basisVec A j) :=
        (toLinearMap (opT A)).map_smul _ _
      rw [hs, opT_basisVec A hj]
    rw [Finset.sum_congr rfl hsmul]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.sum_smul]
    have hsq : ∑ j ∈ A.basis, A.act j i * A.act k j = 0 := by
      rw [Finset.sum_congr rfl fun j _ => mul_comm (A.act j i) (A.act k j)]
      exact A.act_sq k i
    rw [hsq, zero_smul]
  rw [← opT_pr A x, pr_apply, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hs : opT A (opT A (x.coeff (A, i) • basisVec A i)) =
      x.coeff (A, i) • opT A (opT A (basisVec A i)) := by
    have s1 : opT A (x.coeff (A, i) • basisVec A i) = x.coeff (A, i) • opT A (basisVec A i) :=
      (toLinearMap (opT A)).map_smul _ _
    rw [s1]
    exact (toLinearMap (opT A)).map_smul _ _
  rw [hs, hbasis i hi, smul_zero]

theorem projDeg_opT (A : Obj) (n : ℤ) (x : El) :
    projDeg A (n - 1) (opT A x) = opT A (projDeg A n x) := by
  rw [← opT_pr A x]
  change projDeg A (n - 1) (opT A (∑ i ∈ A.basis, x.coeff (A, i) • basisVec A i)) =
    opT A (∑ i ∈ A.basis.filter (fun i => A.deg i = n), x.coeff (A, i) • basisVec A i)
  rw [map_sum, map_sum, map_sum]
  have hterm : ∀ i ∈ A.basis,
      projDeg A (n - 1) (opT A (x.coeff (A, i) • basisVec A i)) =
        if A.deg i = n then opT A (x.coeff (A, i) • basisVec A i) else 0 := by
    intro i hi
    have hs1 : opT A (x.coeff (A, i) • basisVec A i) = x.coeff (A, i) • opT A (basisVec A i) :=
      (toLinearMap (opT A)).map_smul _ _
    have hs2 : projDeg A (n - 1) (x.coeff (A, i) • opT A (basisVec A i)) =
        x.coeff (A, i) • projDeg A (n - 1) (opT A (basisVec A i)) :=
      (toLinearMap (projDeg A (n - 1))).map_smul _ _
    rw [hs1, hs2, opT_basisVec A hi, map_sum]
    have hinner : ∀ j ∈ A.basis,
        projDeg A (n - 1) (A.act j i • basisVec A j) =
          if A.deg i = n then A.act j i • basisVec A j else 0 := by
      intro j hj
      have hs3 : projDeg A (n - 1) (A.act j i • basisVec A j) =
          A.act j i • projDeg A (n - 1) (basisVec A j) :=
        (toLinearMap (projDeg A (n - 1))).map_smul _ _
      rw [hs3, projDeg_basisVec A (n - 1) hj]
      by_cases ha : A.act j i = 0
      · simp [ha]
      · have hd := A.act_deg j i ha
        by_cases hdn : A.deg i = n
        · rw [if_pos (by omega), if_pos hdn]
        · rw [if_neg (by omega), if_neg hdn, smul_zero]
    rw [Finset.sum_congr rfl hinner]
    by_cases hdn : A.deg i = n
    · simp [hdn]
    · simp [hdn]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

/-- Degree-n homogeneous subspace of U (inside El). -/
def degSub (A : Obj) (n : ℤ) (U : AddSubgroup El) : Submodule (ZMod 2) El :=
  { carrier := { x : El | x ∈ U ∧ projDeg A n x = x },
    zero_mem' := ⟨U.zero_mem, map_zero _⟩, add_mem' := fun {x y} hx hy => ⟨U.add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2]⟩,
    smul_mem' := fun c {x} hx => by
      fin_cases c
      · change (0 : ZMod 2) • x ∈ U ∧ projDeg A n ((0 : ZMod 2) • x) = (0 : ZMod 2) • x
        rw [zero_smul]
        exact ⟨U.zero_mem, map_zero _⟩
      · change (1 : ZMod 2) • x ∈ U ∧ projDeg A n ((1 : ZMod 2) • x) = (1 : ZMod 2) • x
        rw [one_smul]
        exact hx }

theorem mem_degSub_iff {A : Obj} {n : ℤ} {U : AddSubgroup El} {x : El} :
    x ∈ degSub A n U ↔ x ∈ U ∧ projDeg A n x = x := Iff.rfl

theorem degSub_le_toSubmodule (A : Obj) (n : ℤ) (U : AddSubgroup El) :
    degSub A n U ≤ toSubmodule U := fun _ hx => hx.1

theorem degSub_inf (A : Obj) (n : ℤ) (U V : AddSubgroup El) :
    degSub A n (U ⊓ V) = degSub A n U ⊓ degSub A n V := by
  ext x
  simp [mem_degSub_iff, and_assoc, and_left_comm]

theorem degSub_sup {A : Obj} (n : ℤ) {U V : AddSubgroup El}
    (hu : IsGood A U) (hv : IsGood A V) :
    degSub A n (U ⊔ V) = degSub A n U ⊔ degSub A n V := by
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨huv, hpx⟩
    rcases AddSubgroup.mem_sup.mp huv with ⟨u, hmu, v, hmv, rfl⟩
    rw [Submodule.mem_sup]
    refine ⟨projDeg A n u, ⟨hu.graded n u hmu, projDeg_projDeg_self A n u⟩,
            projDeg A n v, ⟨hv.graded n v hmv, projDeg_projDeg_self A n v⟩, ?_⟩
    rw [← map_add, hpx]
  · refine sup_le ?_ ?_
    · intro x hx; exact ⟨AddSubgroup.mem_sup_left hx.1, hx.2⟩
    · intro x hx; exact ⟨AddSubgroup.mem_sup_right hx.1, hx.2⟩

theorem degSub_map {A B : Obj} (n : ℤ) {f : El →+ El} {U : AddSubgroup El}
    (hf : IsHom A B f) (hu : IsGood A U) :
    degSub B n (U.map f) = (degSub A n U).map (toLinearMap f) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hpy⟩
    refine ⟨projDeg A n x, ⟨hu.graded n x hx, projDeg_projDeg_self A n x⟩, ?_⟩
    change f (projDeg A n x) = f x
    rw [← hf.graded n x, hpy]
  · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    change projDeg B n (f x) = f x
    rw [hf.graded n x, hpx]

/-- Linear equivalence between fiber A and coordinate functions A.basis -> ZMod 2. -/
def fiberEquiv (A : Obj) : toSubmodule (fiber A) ≃ₗ[ZMod 2] (A.basis → ZMod 2) where
  toFun x k := x.val.coeff (A, k.val)
  map_add' x y := by ext k; rfl
  map_smul' c x := by ext k; rfl
  invFun c := ⟨∑ k ∈ A.basis.attach, c k • basisVec A k.val,
    (fiber A).sum_mem fun k _ => (toSubmodule (fiber A)).smul_mem _ (basisVec_mem_fiber k.2)⟩
  left_inv x := by
    apply Subtype.ext
    change ∑ k ∈ A.basis.attach, x.val.coeff (A, k.val) • basisVec A k.val = x.val
    rw [Finset.sum_attach A.basis (fun k => x.val.coeff (A, k) • basisVec A k)]
    exact (eq_sum_basisVec x.2).symm
  right_inv c := by
    ext k
    change (∑ j ∈ A.basis.attach, c j • basisVec A j.val).coeff (A, k.val) = c k
    rw [coeff_finset_sum, Finset.sum_eq_single k]
    · simp [MonoidAlgebra.coeff_smul_apply, basisVec_apply]
    · intro j _ hjk
      have hne : (A, j.val) ≠ (A, k.val) := by
        intro h; exact hjk (Subtype.ext (Prod.mk.inj h).2)
      simp [MonoidAlgebra.coeff_smul_apply, basisVec_apply, hne]
    · intro hk'; exact False.elim (hk' (Finset.mem_attach _ _))

instance finite_fiber (A : Obj) : Finite (toSubmodule (fiber A)) :=
  Finite.of_equiv (A.basis → ZMod 2) (fiberEquiv A).toEquiv.symm

instance moduleFinite_fiber (A : Obj) : Module.Finite (ZMod 2) (toSubmodule (fiber A)) :=
  Module.Finite.equiv (fiberEquiv A).symm

theorem finrank_fiber (A : Obj) :
    Module.finrank (ZMod 2) (toSubmodule (fiber A)) = A.basis.card := by
  rw [(fiberEquiv A).finrank_eq, Module.finrank_pi, Fintype.card_coe]

theorem finite_of_le_fiber {A : Obj} {U : AddSubgroup El} (hU : U ≤ fiber A) :
    Finite (toSubmodule U) := by
  have hinj : Function.Injective (fun x : toSubmodule U => (⟨x.val, hU x.2⟩ : toSubmodule (fiber A))) :=
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : toSubmodule (fiber A) → El) h)
  exact Finite.of_injective _ hinj

theorem moduleFinite_of_le_fiber {A : Obj} {U : AddSubgroup El} (hU : U ≤ fiber A) :
    Module.Finite (ZMod 2) (toSubmodule U) := by
  have hle : toSubmodule U ≤ toSubmodule (fiber A) := hU
  let e : toSubmodule U ≃ₗ[ZMod 2] Submodule.comap (toSubmodule (fiber A)).subtype (toSubmodule U) :=
    { toFun := fun x => ⟨⟨x.val, hU x.2⟩, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨y.val.val, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e.symm

theorem moduleFinite_degSub {A : Obj} (n : ℤ) {U : AddSubgroup El} (hU : U ≤ fiber A) :
    Module.Finite (ZMod 2) (degSub A n U) := by
  have hle : degSub A n U ≤ toSubmodule (fiber A) := (degSub_le_toSubmodule A n U).trans hU
  let e : degSub A n U ≃ₗ[ZMod 2] Submodule.comap (toSubmodule (fiber A)).subtype (degSub A n U) :=
    { toFun := fun x => ⟨⟨x.val, hle x.2⟩, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨y.val.val, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e.symm

theorem degSub_fiber_finrank (A : Obj) (n : ℤ) :
    Module.finrank (ZMod 2) (degSub A n (fiber A)) =
      (A.basis.filter (fun k => A.deg k = n)).card := by
  let S := A.basis.filter (fun k => A.deg k = n)
  let e : degSub A n (fiber A) ≃ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun x k => x.val.coeff (A, k.val)
      map_add' := fun _ _ => by ext k; rfl
      map_smul' := fun _ _ => by ext k; rfl
      invFun := fun c => ⟨∑ k ∈ S.attach, c k • basisVec A k.val,
        (fiber A).sum_mem fun k _ =>
          (toSubmodule (fiber A)).smul_mem _ (basisVec_mem_fiber (Finset.mem_filter.mp k.2).1),
        by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hs : projDeg A n (c k • basisVec A k.val) = c k • projDeg A n (basisVec A k.val) :=
            (toLinearMap (projDeg A n)).map_smul _ _
          rw [hs, projDeg_basisVec A n (Finset.mem_filter.mp k.2).1,
              if_pos (Finset.mem_filter.mp k.2).2]⟩
      left_inv := fun x => by
        apply Subtype.ext
        change ∑ k ∈ S.attach, x.val.coeff (A, k.val) • basisVec A k.val = x.val
        rw [Finset.sum_attach S (fun k => x.val.coeff (A, k) • basisVec A k)]
        exact x.2.2
      right_inv := fun c => by
        ext k
        change (∑ j ∈ S.attach, c j • basisVec A j.val).coeff (A, k.val) = c k
        rw [coeff_finset_sum, Finset.sum_eq_single k]
        · simp [MonoidAlgebra.coeff_smul_apply, basisVec_apply]
        · intro j _ hjk
          have hne : (A, j.val) ≠ (A, k.val) := by
            intro h; exact hjk (Subtype.ext (Prod.mk.inj h).2)
          simp [MonoidAlgebra.coeff_smul_apply, basisVec_apply, hne]
        · intro hk'; exact False.elim (hk' (Finset.mem_attach _ _)) }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Graded direct sum decomposition of any good subgroup U of fiber A. -/
def gradedEquiv {A : Obj} {U : AddSubgroup El} (hu : IsGood A U) :
    toSubmodule U ≃ₗ[ZMod 2] (∀ n : A.basis.image A.deg, degSub A n.val U) where
  toFun u n := ⟨projDeg A n.val u.val, hu.graded n.val u.val u.2, projDeg_projDeg_self A n.val u.val⟩
  map_add' x y := by
    apply funext; intro n; apply Subtype.ext
    exact (projDeg A n.val).map_add x.val y.val
  map_smul' c u := by
    apply funext; intro n; apply Subtype.ext
    exact (toLinearMap (projDeg A n.val)).map_smul c u.val
  invFun f := ⟨∑ n ∈ (A.basis.image A.deg).attach, (f n).val,
    U.sum_mem fun n _ => (f n).2.1⟩
  left_inv u := by
    apply Subtype.ext
    change ∑ n ∈ (A.basis.image A.deg).attach, projDeg A n.val u.val = u.val
    rw [Finset.sum_attach (A.basis.image A.deg) (fun n => projDeg A n u.val),
        sum_projDeg_eq_pr A u.val, pr_self A (hu.le_fiber u.2)]
  right_inv f := by
    apply funext; intro m; apply Subtype.ext
    change projDeg A m.val (∑ n ∈ (A.basis.image A.deg).attach, (f n).val) = (f m).val
    rw [map_sum, Finset.sum_eq_single m]
    · exact (f m).2.2
    · intro n _ hnm
      have hne : m.val ≠ n.val := fun h => hnm (Subtype.ext h.symm)
      rw [← (f n).2.2, projDeg_projDeg_ne A hne]
    · intro hm'; exact False.elim (hm' (Finset.mem_attach _ _))

theorem finrank_eq_sum_degSub {A : Obj} {U : AddSubgroup El} (hu : IsGood A U) :
    Module.finrank (ZMod 2) (toSubmodule U) =
      ∑ n ∈ A.basis.image A.deg, Module.finrank (ZMod 2) (degSub A n U) := by
  haveI : ∀ n : A.basis.image A.deg, Module.Finite (ZMod 2) (degSub A n.val U) :=
    fun n => moduleFinite_degSub n.val hu.le_fiber
  rw [(gradedEquiv hu).finrank_eq, Module.finrank_pi_fintype,
      ← Finset.sum_attach (A.basis.image A.deg)]
  rfl

/-- Homogeneous basis package for a good subgroup U of fiber A. -/
structure HomogBasis (A : Obj) (U : AddSubgroup El) where
  dim : ℕ
  basis : Module.Basis (Fin dim) (ZMod 2) (toSubmodule U)
  dg : Fin dim → ℤ
  homog : ∀ i : Fin dim, projDeg A (dg i) (basis i).val = (basis i).val

def mkHomogBasis {A : Obj} {U : AddSubgroup El} (hu : IsGood A U) : HomogBasis A U := by
  letI : ∀ n : A.basis.image A.deg, Module.Finite (ZMod 2) (degSub A n.val U) :=
    fun n => moduleFinite_degSub n.val hu.le_fiber
  let bDeg : ∀ n : A.basis.image A.deg,
      Module.Basis (Fin (Module.finrank (ZMod 2) (degSub A n.val U))) (ZMod 2) (degSub A n.val U) :=
    fun n => Module.finBasis (ZMod 2) (degSub A n.val U)
  let bPi : Module.Basis (Σ n : A.basis.image A.deg, Fin (Module.finrank (ZMod 2) (degSub A n.val U)))
      (ZMod 2) (∀ n : A.basis.image A.deg, degSub A n.val U) :=
    Pi.basis bDeg
  let eIdx := Fintype.equivFin (Σ n : A.basis.image A.deg, Fin (Module.finrank (ZMod 2) (degSub A n.val U)))
  let bU : Module.Basis (Fin (Fintype.card (Σ n : A.basis.image A.deg,
      Fin (Module.finrank (ZMod 2) (degSub A n.val U))))) (ZMod 2) (toSubmodule U) :=
    (bPi.map (gradedEquiv hu).symm).reindex eIdx
  refine ⟨_, bU, fun i => (eIdx.symm i).1.val, fun i => ?_⟩
  have hval : (bU i).val = (bDeg (eIdx.symm i).1 (eIdx.symm i).2).val := by
    have h1 : bU i = (gradedEquiv hu).symm (bPi (eIdx.symm i)) := by
      simp only [bU, Module.Basis.reindex_apply, Module.Basis.map_apply]
    rw [h1]
    change ∑ n ∈ (A.basis.image A.deg).attach, (Pi.basis bDeg (eIdx.symm i) n).val = _
    rw [Finset.sum_eq_single (eIdx.symm i).1]
    · simp [Pi.basis_apply]
    · intro n _ hne
      have : Pi.basis bDeg (eIdx.symm i) n = 0 := by
        simp [Pi.basis_apply, Pi.single_eq_of_ne hne]
      rw [this]; rfl
    · intro h'; exact False.elim (h' (Finset.mem_attach _ _))
  rw [hval]
  exact (bDeg (eIdx.symm i).1 (eIdx.symm i).2).2.2

/-- Subobject construction with StrictZero normalization (U = fiber A -> A, id). -/
def subObjData (A : Obj) (U : AddSubgroup El) (hu : IsGood A U) :
    { p : Obj × (El →+ El) //
      IsHom p.1 A p.2 ∧
      (fiber p.1 ⊓ (⊥ : AddSubgroup El).comap p.2 = ⊥) ∧
      (fiber p.1).map p.2 = U ∧
      (U = fiber A → p.1 = A ∧ p.2 = pr A) } := by
  by_cases hfull : U = fiber A
  · refine ⟨(A, pr A), isHom_id A, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
    · ext x
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨hx, hpr⟩; rw [pr_self A hx] at hpr; exact hpr
      · rintro rfl; exact ⟨AddSubgroup.zero_mem _, map_zero _⟩
    · subst hfull
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; rw [pr_self A hy]; exact hy
      · intro hx; exact ⟨x, hx, pr_self A hx⟩
  · by_cases hbot : U = ⊥
    · refine ⟨(0, 0), isHom_zero 0 A, ?_, ?_, fun hf => False.elim (hfull hf)⟩
      · rw [fiber_zero]; simp
      · subst hbot; rw [fiber_zero]; simp
    · let hb := mkHomogBasis hu
      have hd : 0 < hb.dim := by
        by_contra h0
        have hdim0 : hb.dim = 0 := Nat.eq_zero_of_not_pos h0
        apply hbot
        ext x
        simp only [AddSubgroup.mem_bot]
        constructor
        · intro hx
          have h0' : (⟨x, hx⟩ : toSubmodule U) = 0 := by
            rw [← hb.basis.sum_repr ⟨x, hx⟩]
            apply Finset.sum_eq_zero
            intro i _
            exact Fin.elim0 (hdim0 ▸ i)
          exact congrArg Subtype.val h0'
        · rintro rfl; exact U.zero_mem
      let M : Fin hb.dim → Fin hb.dim → ZMod 2 :=
        fun j i => hb.basis.repr ⟨opT A (hb.basis i).val, hu.t_inv _ (hb.basis i).2⟩ j
      have hdeg : ∀ j i, M j i ≠ 0 → hb.dg j = hb.dg i - 1 := by
        intro j i hne
        have hT : opT A (hb.basis i).val = ∑ k : Fin hb.dim, M k i • (hb.basis k).val := by
          have hr := congrArg Subtype.val (hb.basis.sum_repr ⟨opT A (hb.basis i).val, hu.t_inv _ (hb.basis i).2⟩)
          rw [Submodule.coe_sum] at hr
          exact hr.symm
        have hp1 : projDeg A (hb.dg i - 1) (opT A (hb.basis i).val) = opT A (hb.basis i).val := by
          rw [projDeg_opT A (hb.dg i), hb.homog i]
        have hp2 : projDeg A (hb.dg j) (opT A (hb.basis i).val) =
            ∑ k : Fin hb.dim, (if hb.dg k = hb.dg j then M k i else 0) • (hb.basis k).val := by
          rw [hT, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hs : projDeg A (hb.dg j) (M k i • (hb.basis k).val) =
              M k i • projDeg A (hb.dg j) (hb.basis k).val :=
            (toLinearMap (projDeg A (hb.dg j))).map_smul _ _
          rw [hs]
          by_cases hk : hb.dg k = hb.dg j
          · rw [if_pos hk, ← hk, hb.homog k]
          · rw [if_neg hk, ← hb.homog k, projDeg_projDeg_ne A (Ne.symm hk), smul_zero, zero_smul]
        by_contra hneq
        have hzero : projDeg A (hb.dg j) (opT A (hb.basis i).val) = 0 := by
          rw [← hp1, projDeg_projDeg_ne A hneq]
        rw [hp2] at hzero
        have hsum0 : (∑ k : Fin hb.dim, (if hb.dg k = hb.dg j then M k i else 0) • hb.basis k : toSubmodule U) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          exact hzero
        have hcoeff := congrArg (fun v => hb.basis.repr v j) hsum0
        rw [map_sum, map_zero, finsupp_sum_apply, Finsupp.zero_apply, Finset.sum_eq_single j] at hcoeff
        · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
              smul_eq_mul, mul_one, if_pos rfl] at hcoeff
          exact hne hcoeff
        · intro k _ hkj
          rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hkj.symm, smul_zero]
        · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
      have hsq : ∀ k i, ∑ j : Fin hb.dim, M k j * M j i = 0 := by
        intro k i
        have h1 : opT A (hb.basis i).val = ∑ j : Fin hb.dim, M j i • (hb.basis j).val := by
          have hr := congrArg Subtype.val (hb.basis.sum_repr ⟨opT A (hb.basis i).val, hu.t_inv _ (hb.basis i).2⟩)
          rw [Submodule.coe_sum] at hr
          exact hr.symm
        have h2 : opT A (opT A (hb.basis i).val) =
            ∑ j : Fin hb.dim, M j i • opT A (hb.basis j).val := by
          rw [h1, map_sum]
          refine Finset.sum_congr rfl fun j _ => (toLinearMap (opT A)).map_smul _ _
        rw [opT_sq A] at h2
        have h3 : (∑ j : Fin hb.dim, M j i • (⟨opT A (hb.basis j).val, hu.t_inv _ (hb.basis j).2⟩ : toSubmodule U)) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          exact h2.symm
        have h4 := congrArg (fun v => hb.basis.repr v k) h3
        rw [map_sum, map_zero, finsupp_sum_apply, Finsupp.zero_apply] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      let S := Obj.ofNZ (NZ.ofFin 0 hb.dim hd hb.dg M hdeg hsq)
      let f : El →+ El := mkMap S fun k =>
        if h : ∃ i : Fin hb.dim, k = Key.single 0 i.val then (hb.basis h.choose).val else 0
      have hf_basis : ∀ i : Fin hb.dim, f (basisVec S (Key.single 0 i.val)) = (hb.basis i).val := by
        intro i
        rw [mkMap_basisVec S _ (NZ.ofFin_mem_basis 0 hb.dim hd hb.dg M hdeg hsq i)]
        have hi : ∃ a : Fin hb.dim, Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
        have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
        rw [dif_pos hi, hci]
      have hf_hom : IsHom S A f := by
        refine mkMap_isHom ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
          have hi : ∃ a : Fin hb.dim, Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
          have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
          rw [dif_pos hi, hci]
          exact hu.le_fiber (hb.basis i).2
        · intro k hk n
          rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
          have hi : ∃ a : Fin hb.dim, Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
          have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
          rw [dif_pos hi, hci]
          change projDeg A n (hb.basis i).val = if (NZ.ofFin 0 hb.dim hd hb.dg M hdeg hsq).deg _ = n then _ else _
          rw [NZ.ofFin_deg]
          by_cases hdn : hb.dg i = n
          · rw [if_pos hdn, ← hdn, hb.homog i]
          · rw [if_neg hdn, ← hb.homog i, projDeg_projDeg_ne A (Ne.symm hdn)]
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
          have hi : ∃ a : Fin hb.dim, Key.single 0 i.val = Key.single 0 a.val := ⟨i, rfl⟩
          have hci : hi.choose = i := Fin.ext (Key.single_injective 0 hi.choose_spec.symm)
          rw [dif_pos hi, hci]
          change opT A (hb.basis i).val =
            ∑ j ∈ Finset.univ.image (fun a : Fin hb.dim => Key.single 0 a.val), _
          rw [Finset.sum_image (fun x _ y _ h => Fin.ext (Key.single_injective 0 h))]
          have hr : opT A (hb.basis i).val = ∑ j : Fin hb.dim, M j i • (hb.basis j).val := by
            have h := congrArg Subtype.val (hb.basis.sum_repr ⟨opT A (hb.basis i).val, hu.t_inv _ (hb.basis i).2⟩)
            rw [Submodule.coe_sum] at h
            exact h.symm
          rw [hr]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : ∃ a : Fin hb.dim, Key.single 0 j.val = Key.single 0 a.val := ⟨j, rfl⟩
          have hcj : hj.choose = j := Fin.ext (Key.single_injective 0 hj.choose_spec.symm)
          rw [dif_pos hj, hcj]
          change M j i • (hb.basis j).val =
            (NZ.ofFin 0 hb.dim hd hb.dg M hdeg hsq).act (Key.single 0 j.val) (Key.single 0 i.val) • (hb.basis j).val
          rw [NZ.ofFin_act]
      refine ⟨(S, f), hf_hom, ?_, ?_, fun hf => False.elim (hfull hf)⟩
      · ext x
        simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, AddSubgroup.mem_bot]
        constructor
        · rintro ⟨hx, hfx⟩
          rw [eq_sum_basisVec hx] at hfx ⊢
          change f (∑ k ∈ Finset.univ.image (fun i : Fin hb.dim => Key.single 0 i.val), _) = 0 at hfx
          rw [Finset.sum_image (fun a _ b _ h => Fin.ext (Key.single_injective 0 h)), map_sum] at hfx
          have hsum0 : (∑ i : Fin hb.dim, x.coeff (S, Key.single 0 i.val) • hb.basis i : toSubmodule U) = 0 := by
            apply Subtype.ext
            simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
            rw [← hfx]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hs : f (x.coeff (S, Key.single 0 i.val) • basisVec S (Key.single 0 i.val)) =
                x.coeff (S, Key.single 0 i.val) • f (basisVec S (Key.single 0 i.val)) :=
              (toLinearMap f).map_smul _ _
            rw [hs, hf_basis i]
          change ∑ k ∈ Finset.univ.image (fun i : Fin hb.dim => Key.single 0 i.val), _ = 0
          rw [Finset.sum_image (fun a _ b _ h => Fin.ext (Key.single_injective 0 h))]
          apply Finset.sum_eq_zero
          intro i _
          have hci := congrArg (fun v => hb.basis.repr v i) hsum0
          rw [map_sum, map_zero, finsupp_sum_apply, Finsupp.zero_apply, Finset.sum_eq_single i] at hci
          · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
                smul_eq_mul, mul_one] at hci
            rw [hci, zero_smul]
          · intro j _ hji
            rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm, smul_zero]
          · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
        · rintro rfl; exact ⟨AddSubgroup.zero_mem _, map_zero _⟩
      · ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [eq_sum_basisVec hx, map_sum]
          refine U.sum_mem fun k hk => ?_
          rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
          have hs : f (x.coeff (S, Key.single 0 i.val) • basisVec S (Key.single 0 i.val)) =
              x.coeff (S, Key.single 0 i.val) • f (basisVec S (Key.single 0 i.val)) :=
            (toLinearMap f).map_smul _ _
          rw [hs, hf_basis i]
          exact (toSubmodule U).smul_mem _ (hb.basis i).2
        · intro hy
          let x : El := ∑ i : Fin hb.dim, hb.basis.repr ⟨y, hy⟩ i • basisVec S (Key.single 0 i.val)
          refine ⟨x, (fiber S).sum_mem fun i _ =>
            (toSubmodule (fiber S)).smul_mem _ (basisVec_mem_fiber (NZ.ofFin_mem_basis 0 hb.dim hd hb.dg M hdeg hsq i)), ?_⟩
          simp only [x, map_sum]
          have hterm : ∀ i : Fin hb.dim,
              f (hb.basis.repr ⟨y, hy⟩ i • basisVec S (Key.single 0 i.val)) =
                hb.basis.repr ⟨y, hy⟩ i • (hb.basis i).val := by
            intro i
            have hs : f (hb.basis.repr ⟨y, hy⟩ i • basisVec S (Key.single 0 i.val)) =
                hb.basis.repr ⟨y, hy⟩ i • f (basisVec S (Key.single 0 i.val)) :=
              (toLinearMap f).map_smul _ _
            rw [hs, hf_basis i]
          rw [Finset.sum_congr rfl fun i _ => hterm i]
          have hr := congrArg Subtype.val (hb.basis.sum_repr ⟨y, hy⟩)
          rw [Submodule.coe_sum] at hr
          exact hr

set_option maxHeartbeats 800000 in
/-- Quotient construction via graded complement, with StrictZero normalization (U = bot -> A, id). -/
def quotObjData (A : Obj) (U : AddSubgroup El) (hu : IsGood A U) :
    { p : Obj × (El →+ El) //
      IsHom A p.1 p.2 ∧
      (fiber A).map p.2 = fiber p.1 ∧
      (fiber A ⊓ (⊥ : AddSubgroup El).comap p.2 = U) ∧
      (U = ⊥ → p.1 = A ∧ p.2 = pr A) } := by
  by_cases hbot : U = ⊥
  · refine ⟨(A, pr A), isHom_id A, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; rw [pr_self A hy]; exact hy
      · intro hx; exact ⟨x, hx, pr_self A hx⟩
    · subst hbot
      ext x
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨hx, hpr⟩; rw [pr_self A hx] at hpr; exact hpr
      · rintro rfl; exact ⟨AddSubgroup.zero_mem _, map_zero _⟩
  · by_cases hfull : U = fiber A
    · refine ⟨(0, 0), isHom_zero A 0, ?_, ?_, fun hb => False.elim (hbot hb)⟩
      · rw [fiber_zero]; ext x; simp
      · subst hfull; ext x; simp
    · letI : ∀ n : A.basis.image A.deg, Module.Finite (ZMod 2) (degSub A n.val (fiber A)) :=
        fun n => moduleFinite_degSub n.val le_rfl
      -- Choose a ZMod 2-complement W_n of degSub A n U inside degSub A n (fiber A) for each degree n.
      let Uin (n : A.basis.image A.deg) : Submodule (ZMod 2) (degSub A n.val (fiber A)) :=
        Submodule.comap (degSub A n.val (fiber A)).subtype (degSub A n.val U)
      let Wsub (n : A.basis.image A.deg) : Submodule (ZMod 2) (degSub A n.val (fiber A)) :=
        (Submodule.exists_isCompl (Uin n)).choose
      have hCompl : ∀ n : A.basis.image A.deg, IsCompl (Uin n) (Wsub n) :=
        fun n => (Submodule.exists_isCompl (Uin n)).choose_spec
      let Wn (n : A.basis.image A.deg) : Submodule (ZMod 2) El :=
        (Wsub n).map (degSub A n.val (fiber A)).subtype
      -- Projection onto W_n along U_n on degSub A n (fiber A)
      let pDeg (n : A.basis.image A.deg) : degSub A n.val (fiber A) →ₗ[ZMod 2] Wsub n :=
        LinearMap.comp (Submodule.linearProjOfIsCompl (Wsub n) (Uin n) (hCompl n).symm) LinearMap.id
      -- Global graded projection pi : El ->+ El landing in W = sum_n W_n, with ker = U on fiber A
      let toDeg (n : A.basis.image A.deg) : El →ₗ[ZMod 2] degSub A n.val (fiber A) :=
        { toFun := fun x => ⟨projDeg A n.val x, projDeg_mem_fiber A n.val x, projDeg_projDeg_self A n.val x⟩
          map_add' := fun x y => by apply Subtype.ext; exact map_add _ _ _
          map_smul' := fun c x => by
            apply Subtype.ext
            exact (toLinearMap (projDeg A n.val)).map_smul c x }
      let piDeg (n : A.basis.image A.deg) : El →ₗ[ZMod 2] El :=
        ((degSub A n.val (fiber A)).subtype.comp (Wsub n).subtype).comp ((pDeg n).comp (toDeg n))
      let piLin : El →ₗ[ZMod 2] El := ∑ n : A.basis.image A.deg, piDeg n
      let W : Submodule (ZMod 2) El := ⨆ n : A.basis.image A.deg, Wn n
      have hpiDeg_mem : ∀ (n : A.basis.image A.deg) (x : El), piDeg n x ∈ Wn n := by
        intro n x
        exact ⟨_, (pDeg n _).2, rfl⟩
      have hpiDeg_deg : ∀ (n : A.basis.image A.deg) (x : El), projDeg A n.val (piDeg n x) = piDeg n x := by
        intro n x
        exact (pDeg n _).val.2.2
      have hpiDeg_apply_mem : ∀ (n : A.basis.image A.deg) (x : degSub A n.val (fiber A)),
          piDeg n x.val = (pDeg n x).val.val := by
        intro n x
        dsimp only [piDeg, toDeg, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk]
        have hx : (⟨projDeg A n.val x.val, projDeg_mem_fiber A n.val x.val, projDeg_projDeg_self A n.val x.val⟩ :
            degSub A n.val (fiber A)) = x := Subtype.ext x.2.2
        rw [hx]
      have hpi_mem_W : ∀ x : El, piLin x ∈ W := by
        intro x
        rw [LinearMap.sum_apply]
        exact Submodule.sum_mem W fun n _ => le_iSup Wn n (hpiDeg_mem n x)
      have hW_le_fiber : W ≤ toSubmodule (fiber A) := by
        refine iSup_le fun n => ?_
        rintro _ ⟨y, _, rfl⟩
        exact y.2.1
      have hpi_projDeg : ∀ (m : ℤ) (x : El), projDeg A m (piLin x) = piLin (projDeg A m x) := by
        intro m x
        rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hmn : m = n.val
        · subst hmn
          rw [hpiDeg_deg n x]
          dsimp only [piDeg, toDeg, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk]
          exact congrArg (fun v : degSub A n.val (fiber A) => (pDeg n v).val.val)
            (Subtype.ext (projDeg_projDeg_self A n.val x).symm)
        · rw [← hpiDeg_deg n x, projDeg_projDeg_ne A hmn]
          symm
          dsimp only [piDeg, toDeg, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk]
          have h0 : (⟨projDeg A n.val (projDeg A m x), projDeg_mem_fiber A n.val _,
              projDeg_projDeg_self A n.val _⟩ : degSub A n.val (fiber A)) = 0 := by
            apply Subtype.ext
            exact projDeg_projDeg_ne A (Ne.symm hmn) x
          rw [h0, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
      have hpi_zero_of_U : ∀ x ∈ U, piLin x = 0 := by
        intro x hx
        rw [LinearMap.sum_apply]
        apply Finset.sum_eq_zero
        intro n _
        dsimp only [piDeg, toDeg, pDeg, LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_subtype,
          LinearMap.coe_mk, AddHom.coe_mk]
        let uEl : Uin n :=
          ⟨⟨projDeg A n.val x, projDeg_mem_fiber A n.val x, projDeg_projDeg_self A n.val x⟩,
            ⟨hu.graded n.val x hx, projDeg_projDeg_self A n.val x⟩⟩
        have hres := Submodule.linearProjOfIsCompl_apply_right (hCompl n).symm uEl
        exact congrArg (fun z : Wsub n => z.val.val) hres
      have hpi_id_of_W : ∀ w ∈ W, piLin w = w := by
        intro w hw
        have hle : W ≤ LinearMap.ker (piLin - LinearMap.id) := by
          refine iSup_le fun n => ?_
          rintro _ ⟨z, hz, rfl⟩
          change piLin z.val - z.val = 0
          rw [sub_eq_zero, LinearMap.sum_apply, Finset.sum_eq_single n]
          · rw [hpiDeg_apply_mem n z]
            dsimp only [pDeg, LinearMap.comp_apply, LinearMap.id_apply]
            exact congrArg (fun q : Wsub n => q.val.val)
              (Submodule.linearProjOfIsCompl_apply_left (hCompl n).symm ⟨z, hz⟩)
          · intro m _ hmn
            dsimp only [piDeg, toDeg, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk]
            have h0 : (⟨projDeg A m.val z.val, projDeg_mem_fiber A m.val _,
                projDeg_projDeg_self A m.val _⟩ : degSub A m.val (fiber A)) = 0 := by
              apply Subtype.ext
              change projDeg A m.val z.val = 0
              rw [← z.2.2, projDeg_projDeg_ne A (fun h => hmn (Subtype.ext h))]
            rw [h0, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
          · intro hn'; exact False.elim (hn' (Finset.mem_univ n))
        exact sub_eq_zero.mp (hle hw)
      have hsub_mem_U : ∀ x ∈ fiber A, x - piLin x ∈ U := by
        intro x hx
        have hsum : x = ∑ n : A.basis.image A.deg, projDeg A n.val x := by
          change x = ∑ n ∈ (A.basis.image A.deg).attach, projDeg A n.val x
          rw [Finset.sum_attach (A.basis.image A.deg) (fun n => projDeg A n x),
              sum_projDeg_eq_pr A x, pr_self A hx]
        have hx_eq : x - piLin x = ∑ n : A.basis.image A.deg, (projDeg A n.val x - piDeg n x) := by
          rw [Finset.sum_sub_distrib, ← hsum, LinearMap.sum_apply]
        rw [hx_eq]
        refine U.sum_mem fun n _ => ?_
        let xn : degSub A n.val (fiber A) :=
          ⟨projDeg A n.val x, projDeg_mem_fiber A n.val x, projDeg_projDeg_self A n.val x⟩
        have hmem_sup : xn ∈ Uin n ⊔ Wsub n := by
          rw [(hCompl n).sup_eq_top]
          trivial
        rcases Submodule.mem_sup.mp hmem_sup with ⟨u, hu_mem, w, hw_mem, huw⟩
        have hpw : (pDeg n xn).val = w := by
          rw [← huw, map_add]
          dsimp only [pDeg, LinearMap.comp_apply, LinearMap.id_apply]
          have h1 : Submodule.linearProjOfIsCompl (Wsub n) (Uin n) (hCompl n).symm u = 0 :=
            Submodule.linearProjOfIsCompl_apply_right (hCompl n).symm ⟨u, hu_mem⟩
          have h2 : Submodule.linearProjOfIsCompl (Wsub n) (Uin n) (hCompl n).symm w = ⟨w, hw_mem⟩ :=
            Submodule.linearProjOfIsCompl_apply_left (hCompl n).symm ⟨w, hw_mem⟩
          rw [h1, h2, zero_add]
        have hpi_eq : piDeg n x = w.val := congrArg Subtype.val hpw
        have hsub_eq : projDeg A n.val x - piDeg n x = u.val := by
          rw [hpi_eq]
          have hval : u.val + w.val = projDeg A n.val x := congrArg Subtype.val huw
          rw [← hval, add_sub_cancel_right]
        rw [hsub_eq]
        exact hu_mem.1
      have hker_pi : ∀ x ∈ fiber A, piLin x = 0 ↔ x ∈ U := by
        intro x hx
        constructor
        · intro h0
          have hm := hsub_mem_U x hx
          rwa [h0, sub_zero] at hm
        · exact hpi_zero_of_U x
      -- Build a homogeneous basis of W via Wn : Submodule (ZMod 2) El
      have hWn_le_fiber : ∀ n : A.basis.image A.deg, Wn n ≤ toSubmodule (fiber A) := by
        intro n
        rintro _ ⟨y, _, rfl⟩
        exact y.2.1
      have hWn_deg : ∀ (n : A.basis.image A.deg) (z : Wn n), projDeg A n.val z.val = z.val := by
        intro n z
        rcases z.2 with ⟨y, _, hy⟩
        rw [← hy]
        exact y.2.2
      have hpiDeg_eq_self_of_Wn : ∀ (n : A.basis.image A.deg) (z : Wn n), piDeg n z.val = z.val := by
        intro n z
        rcases z.2 with ⟨y, hyW, hy⟩
        rw [← hy]
        change piDeg n y.val = y.val
        rw [hpiDeg_apply_mem n y]
        dsimp only [pDeg, LinearMap.comp_apply, LinearMap.id_apply]
        exact congrArg (fun q : Wsub n => q.val.val)
          (Submodule.linearProjOfIsCompl_apply_left (hCompl n).symm ⟨y, hyW⟩)
      have hpiDeg_eq_zero_of_ne : ∀ (n m : A.basis.image A.deg), n ≠ m →
          ∀ (z : Wn m), piDeg n z.val = 0 := by
        intro n m hnm z
        dsimp only [piDeg, toDeg, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk]
        have h0 : (⟨projDeg A n.val z.val, projDeg_mem_fiber A n.val _,
            projDeg_projDeg_self A n.val _⟩ : degSub A n.val (fiber A)) = 0 := by
          apply Subtype.ext
          change projDeg A n.val z.val = 0
          rw [← hWn_deg m z, projDeg_projDeg_ne A (fun h => hnm (Subtype.ext h))]
        rw [h0, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
      have hfinWn : ∀ n : A.basis.image A.deg, Finite (Wn n) := fun n =>
        Finite.of_injective (fun y : Wn n => (⟨y.val, hWn_le_fiber n y.2⟩ : toSubmodule (fiber A)))
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : toSubmodule (fiber A) → El) h))
      letI : ∀ n : A.basis.image A.deg, Module.Finite (ZMod 2) (Wn n) :=
        fun n => @Module.Finite.of_finite _ _ _ _ _ (hfinWn n)
      let bW : ∀ n : A.basis.image A.deg,
          Module.Basis (Fin (Module.finrank (ZMod 2) (Wn n))) (ZMod 2) (Wn n) :=
        fun n => Module.finBasis (ZMod 2) (Wn n)
      let d' : ℕ := Fintype.card (Σ n : A.basis.image A.deg, Fin (Module.finrank (ZMod 2) (Wn n)))
      let eIdx : (Σ n : A.basis.image A.deg, Fin (Module.finrank (ZMod 2) (Wn n))) ≃ Fin d' :=
        Fintype.equivFin (Σ n : A.basis.image A.deg, Fin (Module.finrank (ZMod 2) (Wn n)))
      let eW : W ≃ₗ[ZMod 2] (∀ n : A.basis.image A.deg, Wn n) :=
        { toFun := fun w n => ⟨piDeg n w.val, hpiDeg_mem n w.val⟩
          map_add' := fun x y => by
            apply funext; intro n; apply Subtype.ext
            exact map_add (piDeg n) x.val y.val
          map_smul' := fun c w => by
            apply funext; intro n; apply Subtype.ext
            exact map_smul (piDeg n) c w.val
          invFun := fun f => ⟨∑ n : A.basis.image A.deg, (f n).val,
            Submodule.sum_mem W fun n _ => le_iSup Wn n (f n).2⟩
          left_inv := fun w => by
            apply Subtype.ext
            change ∑ n : A.basis.image A.deg, piDeg n w.val = w.val
            rw [← LinearMap.sum_apply]
            exact hpi_id_of_W w.val w.2
          right_inv := fun f => by
            apply funext; intro n; apply Subtype.ext
            change piDeg n (∑ m : A.basis.image A.deg, (f m).val) = (f n).val
            rw [map_sum, Finset.sum_eq_single n]
            · exact hpiDeg_eq_self_of_Wn n (f n)
            · intro m _ hmn
              exact hpiDeg_eq_zero_of_ne n m (Ne.symm hmn) (f m)
            · intro hn'; exact False.elim (hn' (Finset.mem_univ n)) }
      let cBasis : Module.Basis (Fin d') (ZMod 2) W :=
        ((Pi.basis bW).map eW.symm).reindex eIdx
      have hd' : 0 < d' := by
        by_contra h0
        have hd0 : d' = 0 := Nat.eq_zero_of_not_pos h0
        apply hfull
        apply le_antisymm hu.le_fiber
        intro x hx
        rw [← hker_pi x hx]
        have hw0 : (⟨piLin x, hpi_mem_W x⟩ : W) = 0 := by
          rw [← cBasis.sum_repr ⟨piLin x, hpi_mem_W x⟩]
          apply Finset.sum_eq_zero
          intro i _
          exact Fin.elim0 (hd0 ▸ i)
        exact congrArg Subtype.val hw0
      let dg' : Fin d' → ℤ := fun i => (eIdx.symm i).1.val
      have hc_homog : ∀ i : Fin d', projDeg A (dg' i) (cBasis i).val = (cBasis i).val := by
        intro i
        have hval : (cBasis i).val = (bW (eIdx.symm i).1 (eIdx.symm i).2).val := by
          have h1 : cBasis i = eW.symm (Pi.basis bW (eIdx.symm i)) := by
            simp only [cBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]
          rw [h1]
          change ∑ n : A.basis.image A.deg, (Pi.basis bW (eIdx.symm i) n).val = _
          rw [Finset.sum_eq_single (eIdx.symm i).1]
          · simp [Pi.basis_apply]
          · intro n _ hne
            have : Pi.basis bW (eIdx.symm i) n = 0 := by
              simp [Pi.basis_apply, Pi.single_eq_of_ne hne]
            rw [this]; rfl
          · intro h'; exact False.elim (h' (Finset.mem_univ _))
        rw [hval]
        exact hWn_deg (eIdx.symm i).1 (bW (eIdx.symm i).1 (eIdx.symm i).2)
      have hpi_opT_pi : ∀ x ∈ fiber A, piLin (opT A (piLin x)) = piLin (opT A x) := by
        intro x hx
        have hdiff : x - piLin x ∈ U := hsub_mem_U x hx
        have ht : opT A (x - piLin x) ∈ U := hu.t_inv _ hdiff
        have h0 := hpi_zero_of_U _ ht
        rw [map_sub, map_sub, sub_eq_zero] at h0
        exact h0.symm
      let M' : Fin d' → Fin d' → ZMod 2 :=
        fun j i => cBasis.repr ⟨piLin (opT A (cBasis i).val), hpi_mem_W _⟩ j
      have hdeg' : ∀ j i, M' j i ≠ 0 → dg' j = dg' i - 1 := by
        intro j i hne
        have hT : piLin (opT A (cBasis i).val) = ∑ k : Fin d', M' k i • (cBasis k).val := by
          have hr := congrArg Subtype.val (cBasis.sum_repr ⟨piLin (opT A (cBasis i).val), hpi_mem_W _⟩)
          rw [Submodule.coe_sum] at hr
          exact hr.symm
        have hp1 : projDeg A (dg' i - 1) (piLin (opT A (cBasis i).val)) = piLin (opT A (cBasis i).val) := by
          rw [hpi_projDeg, projDeg_opT A (dg' i), hc_homog i]
        have hp2 : projDeg A (dg' j) (piLin (opT A (cBasis i).val)) =
            ∑ k : Fin d', (if dg' k = dg' j then M' k i else 0) • (cBasis k).val := by
          rw [hT, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hs : projDeg A (dg' j) (M' k i • (cBasis k).val) =
              M' k i • projDeg A (dg' j) (cBasis k).val :=
            (toLinearMap (projDeg A (dg' j))).map_smul _ _
          rw [hs]
          by_cases hk : dg' k = dg' j
          · rw [if_pos hk, ← hk, hc_homog k]
          · rw [if_neg hk, ← hc_homog k, projDeg_projDeg_ne A (Ne.symm hk), smul_zero, zero_smul]
        by_contra hneq
        have hzero : projDeg A (dg' j) (piLin (opT A (cBasis i).val)) = 0 := by
          rw [← hp1, projDeg_projDeg_ne A hneq]
        rw [hp2] at hzero
        have hsum0 : (∑ k : Fin d', (if dg' k = dg' j then M' k i else 0) • cBasis k : W) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          exact hzero
        have hcoeff := congrArg (fun v => cBasis.repr v j) hsum0
        rw [map_sum, map_zero, finsupp_sum_apply, Finsupp.zero_apply, Finset.sum_eq_single j] at hcoeff
        · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
              smul_eq_mul, mul_one, if_pos rfl] at hcoeff
          exact hne hcoeff
        · intro k _ hkj
          rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hkj.symm, smul_zero]
        · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
      have hsq' : ∀ k i, ∑ j : Fin d', M' k j * M' j i = 0 := by
        intro k i
        have h1 : piLin (opT A (cBasis i).val) = ∑ j : Fin d', M' j i • (cBasis j).val := by
          have hr := congrArg Subtype.val (cBasis.sum_repr ⟨piLin (opT A (cBasis i).val), hpi_mem_W _⟩)
          rw [Submodule.coe_sum] at hr
          exact hr.symm
        have h2 : piLin (opT A (piLin (opT A (cBasis i).val))) =
            ∑ j : Fin d', M' j i • piLin (opT A (cBasis j).val) := by
          rw [h1, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have s1 : opT A (M' j i • (cBasis j).val) = M' j i • opT A (cBasis j).val :=
            (toLinearMap (opT A)).map_smul _ _
          rw [s1, map_smul]
        rw [hpi_opT_pi _ (opT_mem_fiber A _), opT_sq A, map_zero] at h2
        have h3 : (∑ j : Fin d', M' j i • (⟨piLin (opT A (cBasis j).val), hpi_mem_W _⟩ : W)) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          exact h2.symm
        have h4 := congrArg (fun v => cBasis.repr v k) h3
        rw [map_sum, map_zero, finsupp_sum_apply, Finsupp.zero_apply] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      let Q := Obj.ofNZ (NZ.ofFin 0 d' hd' dg' M' hdeg' hsq')
      let q : El →+ El :=
        { toFun := fun x => ∑ i : Fin d', cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • basisVec Q (Key.single 0 i.val)
          map_zero' := by
            have h0 : (⟨piLin (pr A 0), hpi_mem_W _⟩ : W) = 0 := by apply Subtype.ext; simp
            rw [h0, map_zero]; simp
          map_add' := fun x y => by
            have ha : (⟨piLin (pr A (x + y)), hpi_mem_W _⟩ : W) =
                ⟨piLin (pr A x), hpi_mem_W _⟩ + ⟨piLin (pr A y), hpi_mem_W _⟩ := by
              apply Subtype.ext; simp
            rw [ha, map_add]
            simp only [Finsupp.add_apply, add_smul, Finset.sum_add_distrib] }
      have hq_hom : IsHom A Q q := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x
          dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp only [pr_comp_pr_self]
        · intro x
          exact (fiber Q).sum_mem fun i _ =>
            (toSubmodule (fiber Q)).smul_mem _ (basisVec_mem_fiber (NZ.ofFin_mem_basis 0 d' hd' dg' M' hdeg' hsq' i))
        · intro n x
          dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [map_sum]
          have hL : ∀ i : Fin d',
              projDeg Q n (cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • basisVec Q (Key.single 0 i.val)) =
                (if dg' i = n then cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i else 0) • basisVec Q (Key.single 0 i.val) := by
            intro i
            have hs : projDeg Q n (cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • basisVec Q (Key.single 0 i.val)) =
                cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • projDeg Q n (basisVec Q (Key.single 0 i.val)) :=
              (toLinearMap (projDeg Q n)).map_smul _ _
            rw [hs, projDeg_basisVec Q n (NZ.ofFin_mem_basis 0 d' hd' dg' M' hdeg' hsq' i)]
            change _ • (if (NZ.ofFin 0 d' hd' dg' M' hdeg' hsq').deg _ = n then _ else _) = _
            rw [NZ.ofFin_deg]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl fun i _ => hL i]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hp : piLin (pr A (projDeg A n x)) = projDeg A n (piLin (pr A x)) := by
            rw [pr_self A (projDeg_mem_fiber A n x), hpi_projDeg n (pr A x)]
            congr 1
            rw [(isHom_id A).graded n x, pr_self A (projDeg_mem_fiber A n x)]
          have hw : (⟨piLin (pr A (projDeg A n x)), hpi_mem_W _⟩ : W) =
              ∑ k : Fin d', (if dg' k = n then cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ k else 0) • cBasis k := by
            apply Subtype.ext
            dsimp only
            rw [hp]
            have hr := congrArg Subtype.val (cBasis.sum_repr ⟨piLin (pr A x), hpi_mem_W _⟩)
            dsimp only at hr
            conv_lhs => rw [← hr]
            simp only [Submodule.coe_sum, SetLike.val_smul, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hs : projDeg A n (cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ k • (cBasis k).val) =
                cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ k • projDeg A n (cBasis k).val :=
              (toLinearMap (projDeg A n)).map_smul _ _
            rw [hs]
            by_cases hk : dg' k = n
            · rw [if_pos hk, ← hk, hc_homog k]
            · rw [if_neg hk, ← hc_homog k, projDeg_projDeg_ne A (Ne.symm hk), smul_zero, zero_smul]
          rw [hw, map_sum, finsupp_sum_apply, Finset.sum_eq_single i]
          · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
                smul_eq_mul, mul_one]
          · intro k _ hki
            rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hki.symm, smul_zero]
          · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
        · intro x
          dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [map_sum]
          have hL : ∀ i : Fin d',
              opT Q (cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • basisVec Q (Key.single 0 i.val)) =
                ∑ j : Fin d', (cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i * M' j i) • basisVec Q (Key.single 0 j.val) := by
            intro i
            have hs : opT Q (cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • basisVec Q (Key.single 0 i.val)) =
                cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • opT Q (basisVec Q (Key.single 0 i.val)) :=
              (toLinearMap (opT Q)).map_smul _ _
            rw [hs, opT_basisVec Q (NZ.ofFin_mem_basis 0 d' hd' dg' M' hdeg' hsq' i)]
            change _ • ∑ j ∈ Finset.univ.image (fun a : Fin d' => Key.single 0 a.val), _ = _
            rw [Finset.sum_image (fun a _ b _ h => Fin.ext (Key.single_injective 0 h)), Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul]
            congr 1
            change _ * (NZ.ofFin 0 d' hd' dg' M' hdeg' hsq').act (Key.single 0 j.val) (Key.single 0 i.val) = _
            rw [NZ.ofFin_act]
          rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          have hT : (⟨piLin (pr A (opT A x)), hpi_mem_W _⟩ : W) =
              ∑ i : Fin d', cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i •
                (⟨piLin (opT A (cBasis i).val), hpi_mem_W _⟩ : W) := by
            apply Subtype.ext
            dsimp only
            rw [pr_self A (opT_mem_fiber A x), ← opT_pr A x, ← hpi_opT_pi (pr A x) (pr_mem A x)]
            have hr := congrArg Subtype.val (cBasis.sum_repr ⟨piLin (pr A x), hpi_mem_W _⟩)
            dsimp only at hr
            conv_lhs => rw [← hr]
            simp only [Submodule.coe_sum, SetLike.val_smul, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have s1 : opT A (cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • (cBasis i).val) =
                cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i • opT A (cBasis i).val :=
              (toLinearMap (opT A)).map_smul _ _
            rw [s1, map_smul]
          rw [hT, map_sum, finsupp_sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      refine ⟨(Q, q), hq_hom, ?_, ?_, fun hb => False.elim (hbot hb)⟩
      · ext y
        constructor
        · rintro ⟨x, _, rfl⟩; exact hq_hom.tgt_mem x
        · intro hy
          let w : W := ∑ i : Fin d', y.coeff (Q, Key.single 0 i.val) • cBasis i
          refine ⟨w.val, hW_le_fiber w.2, ?_⟩
          dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          have harg : (⟨piLin (pr A w.val), hpi_mem_W _⟩ : W) = w := by
            apply Subtype.ext
            dsimp only
            rw [pr_self A (hW_le_fiber w.2), hpi_id_of_W w.val w.2]
          rw [harg]
          have hcoord : ∀ i : Fin d', cBasis.repr w i = y.coeff (Q, Key.single 0 i.val) := by
            intro i
            simp only [w, map_sum, finsupp_sum_apply]
            rw [Finset.sum_eq_single i]
            · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
                  smul_eq_mul, mul_one]
            · intro k _ hki
              rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hki.symm, smul_zero]
            · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
          simp_rw [hcoord]
          conv_rhs => rw [eq_sum_basisVec hy]
          change _ = ∑ k ∈ Finset.univ.image (fun i : Fin d' => Key.single 0 i.val), _
          rw [Finset.sum_image (fun a _ b _ h => Fin.ext (Key.single_injective 0 h))]
      · ext x
        simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, AddSubgroup.mem_bot]
        constructor
        · rintro ⟨hx, hqx⟩
          rw [← hker_pi x hx]
          have h0 : (⟨piLin (pr A x), hpi_mem_W _⟩ : W) = 0 := by
            rw [← cBasis.sum_repr ⟨piLin (pr A x), hpi_mem_W _⟩]
            apply Finset.sum_eq_zero
            intro i _
            have hcoeff : cBasis.repr ⟨piLin (pr A x), hpi_mem_W _⟩ i = 0 := by
              have ev := congrArg (fun z : El => z.coeff (Q, Key.single 0 i.val)) hqx
              dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at ev
              rw [coeff_finset_sum, Finset.sum_eq_single i] at ev
              · simpa [MonoidAlgebra.coeff_smul_apply, basisVec_apply] using ev
              · intro j _ hji
                have hne : (Q, Key.single 0 j.val) ≠ (Q, Key.single 0 i.val) := by
                  intro h; exact hji (Fin.ext (Key.single_injective 0 (Prod.mk.inj h).2))
                simp [MonoidAlgebra.coeff_smul_apply, basisVec_apply, hne]
              · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
            rw [hcoeff, zero_smul]
          have hv := congrArg Subtype.val h0
          rwa [pr_self A hx] at hv
        · intro hx
          refine ⟨hu.le_fiber hx, ?_⟩
          dsimp only [q, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          have h0 : (⟨piLin (pr A x), hpi_mem_W _⟩ : W) = 0 := by
            apply Subtype.ext
            dsimp only
            rw [pr_self A (hu.le_fiber hx), hpi_zero_of_U x hx]
            rfl
          rw [h0, map_zero]
          simp

/-! ### Tensor product of subgroups and product dimension -/

def sgMul (U V : AddSubgroup El) : AddSubgroup El :=
  AddSubgroup.closure { z : El | ∃ u ∈ U, ∃ v ∈ V, z = u * v }

theorem mul_mem_sgMul {U V : AddSubgroup El} {u v : El} (hu : u ∈ U) (hv : v ∈ V) :
    u * v ∈ sgMul U V :=
  AddSubgroup.subset_closure ⟨u, hu, v, hv, rfl⟩

theorem sgMul_le_iff {U V W : AddSubgroup El} :
    sgMul U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, u * v ∈ W := by
  rw [sgMul, AddSubgroup.closure_le]
  constructor
  · intro h u hu v hv; exact h ⟨u, hu, v, hv, rfl⟩
  · rintro h _ ⟨u, hu, v, hv, rfl⟩; exact h u hu v hv

theorem sgMul_assoc (U V W : AddSubgroup El) : sgMul (sgMul U V) W = sgMul U (sgMul V W) := by
  apply le_antisymm
  · rw [sgMul_le_iff]
    intro x hx w hw
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨u, hu, v, hv, rfl⟩
      rw [mul_assoc]
      exact mul_mem_sgMul hu (mul_mem_sgMul hv hw)
    | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
  · rw [sgMul_le_iff]
    intro u hu y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨v, hv, w, hw, rfl⟩
      rw [← mul_assoc]
      exact mul_mem_sgMul (mul_mem_sgMul hu hv) hw
    | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [mul_neg]; exact AddSubgroup.neg_mem _ ha

theorem sgMul_one_mul (U : AddSubgroup El) : sgMul (fiber 1) U = U := by
  apply le_antisymm
  · rw [sgMul_le_iff]
    intro x hx u hu
    rw [eq_sum_basisVec hx, Obj.one_basis, Finset.sum_singleton]
    have hsmul : (x.coeff (1, 1) • basisVec 1 1) * u = x.coeff (1, 1) • u := by
      rw [Algebra.smul_mul_assoc, ← one_eq_basisVec, one_mul]
    rw [hsmul]
    exact (toSubmodule U).smul_mem _ hu
  · intro u hu
    have h1 : (1 : El) ∈ fiber 1 := basisVec_mem_fiber (Finset.mem_singleton_self 1)
    have hm := mul_mem_sgMul h1 hu
    rwa [one_mul] at hm

theorem sgMul_mul_one (U : AddSubgroup El) : sgMul U (fiber 1) = U := by
  apply le_antisymm
  · rw [sgMul_le_iff]
    intro u hu x hx
    rw [eq_sum_basisVec hx, Obj.one_basis, Finset.sum_singleton]
    have hsmul : u * (x.coeff (1, 1) • basisVec 1 1) = x.coeff (1, 1) • u := by
      rw [Algebra.mul_smul_comm, ← one_eq_basisVec, mul_one]
    rw [hsmul]
    exact (toSubmodule U).smul_mem _ hu
  · intro u hu
    have h1 : (1 : El) ∈ fiber 1 := basisVec_mem_fiber (Finset.mem_singleton_self 1)
    have hm := mul_mem_sgMul hu h1
    rwa [mul_one] at hm

theorem sgMul_fiber (A B : Obj) : sgMul (fiber A) (fiber B) = fiber (A * B) := by
  apply le_antisymm
  · rw [sgMul_le_iff]
    intro u hu v hv
    exact fiber_mul_mem hu hv
  · intro z hz
    rw [eq_sum_basisVec hz]
    refine (sgMul (fiber A) (fiber B)).sum_mem fun k hk => ?_
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [← basisVec_mul]
    exact (toSubmodule (sgMul (fiber A) (fiber B))).smul_mem _
      (mul_mem_sgMul (basisVec_mem_fiber ha) (basisVec_mem_fiber hb))

theorem isGood_sgMul {A B : Obj} {U V : AddSubgroup El} (hu : IsGood A U) (hv : IsGood B V) :
    IsGood (A * B) (sgMul U V) where
  le_fiber := sgMul_le_iff.mpr fun _ hmu _ hmv => fiber_mul_mem (hu.le_fiber hmu) (hv.le_fiber hmv)
  graded n z hz := by
    induction hz using AddSubgroup.closure_induction with
    | mem w hw =>
      rcases hw with ⟨u, hmu, v, hmv, rfl⟩
      rw [projDeg_mul A B n (hu.le_fiber hmu) (hv.le_fiber hmv)]
      exact (sgMul U V).sum_mem fun p _ => mul_mem_sgMul (hu.graded p u hmu) (hv.graded (n - p) v hmv)
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
  t_inv z hz := by
    induction hz using AddSubgroup.closure_induction with
    | mem w hw =>
      rcases hw with ⟨u, hmu, v, hmv, rfl⟩
      rw [opT_mul A B (hu.le_fiber hmu) (hv.le_fiber hmv)]
      exact (sgMul U V).add_mem
        (mul_mem_sgMul (hu.t_inv u hmu) hmv)
        (mul_mem_sgMul hmu (hv.t_inv v hmv))
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha

theorem isAdm_iSup_finset {ι : Type*} (S : Finset ι) (F : ι → AddSubgroup El)
    (hF : ∀ i ∈ S, IsAdm (F i)) : IsAdm (⨆ i ∈ S, F i) := by
  induction S using Finset.induction with
  | empty =>
    have heq : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by
      apply le_antisymm _ bot_le
      refine iSup₂_le fun i hi => False.elim (Finset.notMem_empty i hi)
    rw [heq]; exact isAdm_bot
  | @insert a S ha ih =>
    have heq : (⨆ i ∈ insert a S, F i) = F a ⊔ ⨆ i ∈ S, F i := by
      apply le_antisymm
      · refine iSup₂_le fun i hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | hS
        · exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun i _ => F i) i hS) le_sup_right
      · refine sup_le (le_iSup₂ (f := fun i _ => F i) a (Finset.mem_insert_self a S)) ?_
        exact iSup₂_le fun i hi => le_iSup₂ (f := fun i _ => F i) i (Finset.mem_insert_of_mem hi)
    rw [heq]
    exact isAdm_sup (hF a (Finset.mem_insert_self a S))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem isAdm_sgMul {U V : AddSubgroup El} (hu : IsAdm U) (hv : IsAdm V) : IsAdm (sgMul U V) := by
  obtain ⟨s, hs⟩ := hu.finite
  obtain ⟨t, ht⟩ := hv.finite
  have hdecomp : sgMul U V = ⨆ A ∈ s, ⨆ B ∈ t, sgMul (U ⊓ fiber A) (V ⊓ fiber B) := by
    apply le_antisymm
    · rw [sgMul_le_iff]
      intro u hmu v hmv
      rw [← hs u hmu, ← ht v hmv, Finset.sum_mul]
      refine AddSubgroup.sum_mem _ fun A hAs => ?_
      rw [Finset.mul_sum]
      refine AddSubgroup.sum_mem _ fun B hBt => ?_
      have hmem : pr A u * pr B v ∈ sgMul (U ⊓ fiber A) (V ⊓ fiber B) :=
        mul_mem_sgMul ⟨hu.closed A u hmu, pr_mem A u⟩ ⟨hv.closed B v hmv, pr_mem B v⟩
      have hle1 : sgMul (U ⊓ fiber A) (V ⊓ fiber B) ≤ ⨆ B ∈ t, sgMul (U ⊓ fiber A) (V ⊓ fiber B) :=
        le_iSup₂ (f := fun B _ => sgMul (U ⊓ fiber A) (V ⊓ fiber B)) B hBt
      have hle2 : (⨆ B ∈ t, sgMul (U ⊓ fiber A) (V ⊓ fiber B)) ≤
          ⨆ A ∈ s, ⨆ B ∈ t, sgMul (U ⊓ fiber A) (V ⊓ fiber B) :=
        le_iSup₂ (f := fun A _ => ⨆ B ∈ t, sgMul (U ⊓ fiber A) (V ⊓ fiber B)) A hAs
      exact hle2 (hle1 hmem)
    · refine iSup₂_le fun A _ => iSup₂_le fun B _ => ?_
      rw [sgMul_le_iff]
      intro u hmu v hmv
      exact mul_mem_sgMul hmu.1 hmv.1
  rw [hdecomp]
  have hpiece : ∀ A ∈ s, ∀ B ∈ t, IsAdm (sgMul (U ⊓ fiber A) (V ⊓ fiber B)) := by
    intro A _ B _
    have hg := isGood_sgMul (hu.good_piece A) (hv.good_piece B)
    refine ⟨?_, ?_, ?_⟩
    · intro C x hx
      by_cases h : C = A * B
      · subst h; rwa [pr_self (A * B) (hg.le_fiber hx)]
      · rw [pr_ne h (hg.le_fiber hx)]; exact AddSubgroup.zero_mem _
    · intro C
      by_cases h : C = A * B
      · subst h; rwa [inf_eq_left.mpr hg.le_fiber]
      · have heq : sgMul (U ⊓ fiber A) (V ⊓ fiber B) ⊓ fiber C = ⊥ := by
          ext x
          simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
          constructor
          · rintro ⟨hx1, hx2⟩
            have h1 := pr_self C hx2
            rw [pr_ne h (hg.le_fiber hx1)] at h1
            exact h1.symm
          · rintro rfl; exact ⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩
        rw [heq]; exact isGood_bot C
    · exact ⟨{A * B}, fun x hx => by simp [pr_self (A * B) (hg.le_fiber hx)]⟩
  exact isAdm_iSup_finset s (fun A => ⨆ B ∈ t, sgMul (U ⊓ fiber A) (V ⊓ fiber B)) fun A hAs =>
    isAdm_iSup_finset t (fun B => sgMul (U ⊓ fiber A) (V ⊓ fiber B)) fun B hBt => hpiece A hAs B hBt

theorem slice_mul_of_fiber (A B : Obj) {x y : El} (hx : x ∈ fiber A) (hy : y ∈ fiber B)
    {b : Key} (hb : b ∈ B.basis) :
    slice A B b (x * y) = y.coeff (B, b) • x := by
  conv_lhs => rw [eq_sum_basisVec hy]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single b]
  · rw [Algebra.mul_smul_comm]
    have hs : slice A B b (y.coeff (B, b) • (x * basisVec B b)) =
        y.coeff (B, b) • slice A B b (x * basisVec B b) :=
      (toLinearMap (slice A B b)).map_smul _ _
    rw [hs, slice_mul_basisVec A B hx hb hb, if_pos rfl]
  · intro b' hb' hne
    rw [Algebra.mul_smul_comm]
    have hs : slice A B b (y.coeff (B, b') • (x * basisVec B b')) =
        y.coeff (B, b') • slice A B b (x * basisVec B b') :=
      (toLinearMap (slice A B b)).map_smul _ _
    rw [hs, slice_mul_basisVec A B hx hb' hb, if_neg hne, smul_zero]
  · intro hb'; exact False.elim (hb' hb)

theorem finrank_sgMul {A B : Obj} {U V : AddSubgroup El}
    (hU : U ≤ fiber A) (hV : V ≤ fiber B) :
    Module.finrank (ZMod 2) (toSubmodule (sgMul U V)) =
      Module.finrank (ZMod 2) (toSubmodule U) * Module.finrank (ZMod 2) (toSubmodule V) := by
  letI : Module.Finite (ZMod 2) (toSubmodule U) := moduleFinite_of_le_fiber hU
  letI : Module.Finite (ZMod 2) (toSubmodule V) := moduleFinite_of_le_fiber hV
  let bU := Module.finBasis (ZMod 2) (toSubmodule U)
  let bV := Module.finBasis (ZMod 2) (toSubmodule V)
  let v : Fin (Module.finrank (ZMod 2) (toSubmodule U)) ×
      Fin (Module.finrank (ZMod 2) (toSubmodule V)) → toSubmodule (sgMul U V) :=
    fun p => ⟨(bU p.1).val * (bV p.2).val, mul_mem_sgMul (bU p.1).2 (bV p.2).2⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ p, c p • ((bU p.1).val * (bV p.2).val) = 0 := by
      simpa [v] using congrArg Subtype.val hc
    have hcoeff : ∀ i, ∀ b ∈ B.basis, ∑ j, c (i, j) * (bV j).val.coeff (B, b) = 0 := by
      intro i b hb
      have hslice := congrArg (slice A B b) hval
      rw [map_zero, map_sum] at hslice
      have hterm : ∀ p : Fin _ × Fin _,
          slice A B b (c p • ((bU p.1).val * (bV p.2).val)) =
            (c p * (bV p.2).val.coeff (B, b)) • (bU p.1).val := by
        intro p
        have hs : slice A B b (c p • ((bU p.1).val * (bV p.2).val)) =
            c p • slice A B b ((bU p.1).val * (bV p.2).val) :=
          (toLinearMap (slice A B b)).map_smul _ _
        rw [hs, slice_mul_of_fiber A B (hU (bU p.1).2) (hV (bV p.2).2) hb, smul_smul]
      rw [Finset.sum_congr rfl fun p _ => hterm p, Fintype.sum_prod_type] at hslice
      have hsumU : (∑ i', (∑ j, c (i', j) * (bV j).val.coeff (B, b)) • bU i' : toSubmodule U) = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_smul, ZeroMemClass.coe_zero]
        exact hslice
      have hres := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hsumU i
      exact hres
    rintro ⟨i, j⟩
    have hsumV : (∑ j', c (i, j') • bV j' : toSubmodule V) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simp_rw [SetLike.val_smul]
      have hmem : (∑ j', c (i, j') • (bV j').val) ∈ fiber B :=
        (fiber B).sum_mem fun j' _ => (toSubmodule (fiber B)).smul_mem _ (hV (bV j').2)
      rw [eq_sum_basisVec hmem]
      apply Finset.sum_eq_zero
      intro b hb
      have hev : (∑ j', c (i, j') • (bV j').val).coeff (B, b) = 0 := by
        rw [coeff_finset_sum]
        simpa [MonoidAlgebra.coeff_smul_apply, smul_eq_mul] using hcoeff i b hb
      rw [hev, zero_smul]
    exact Fintype.linearIndependent_iff.mp bV.linearIndependent _ hsumV j
  have hsp : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hsub : sgMul U V ≤ (Submodule.map (toSubmodule (sgMul U V)).subtype
        (Submodule.span (ZMod 2) (Set.range v))).toAddSubgroup := by
      rw [sgMul_le_iff]
      intro u hmu w hmw
      have hu' : u = ∑ i, bU.repr ⟨u, hmu⟩ i • (bU i).val := by
        have h := congrArg Subtype.val (bU.sum_repr ⟨u, hmu⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
      have hw' : w = ∑ j, bV.repr ⟨w, hmw⟩ j • (bV j).val := by
        have h := congrArg Subtype.val (bV.sum_repr ⟨w, hmw⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
      rw [hu', hw', Finset.sum_mul]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      rw [Finset.mul_sum]
      refine AddSubgroup.sum_mem _ fun j _ => ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      refine ⟨(bU.repr ⟨u, hmu⟩ i * bV.repr ⟨w, hmw⟩ j) • v (i, j),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩), rfl⟩
    rcases hsub hz with ⟨y, hy, hyz⟩
    have heq : y = ⟨z, hz⟩ := Subtype.ext hyz
    rwa [← heq]
  let bUV := Module.Basis.mk hli (le_of_eq hsp.symm)
  rw [Module.finrank_eq_card_basis bUV, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end El
end Conjectures.Cuts.Refutea63b9703b11a217a31427206
