import Mathlib
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.FiniteRootDatum

namespace LiuGlobalTransfer
open LFInfra.RootTits
set_option maxHeartbeats 3000000
noncomputable section
variable {ι X Y Γ : Type} [AddCommGroup X] [AddCommGroup Y] [Group Γ] [TopologicalSpace Γ]

theorem chooseLattices (R : FiniteRootDatum ι X Y) :
    ∃ (r : ℕ) (e : X ≃ₗ[ℤ] (Fin r → ℤ)) (f : Y ≃ₗ[ℤ] (Fin r → ℤ)),
      ∀ x y, (∑ i, e x i * f y i) = R.datum.toLinearMap x y := by
  classical
  letI : Module.Finite ℤ X := R.characters
  letI : Module.IsReflexive ℤ X := .of_isPerfPair R.datum.toLinearMap
  let b := Module.finBasis ℤ X
  let f := R.datum.toLinearMap.flip.toPerfPair.trans (b.constr (M' := ℤ) ℤ).symm
  refine ⟨_,b.equivFun,f,?_⟩
  intro x y
  have hf (i) : f y i = R.datum.toLinearMap (b i) y := by
    change f y i = R.datum.toLinearMap.flip.toPerfPair y (b i)
    rw [← b.constr_basis ℤ (f y) i]
    unfold f
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  simp_rw [hf]
  have ht := congrArg (R.datum.toLinearMap.flip y) (b.sum_equivFun x)
  simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.flip_apply] using ht

def transportLattice {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃ₗ[ℤ] N) (a : Γ →* (M ≃ₗ[ℤ] M)) : Γ →* (N ≃ₗ[ℤ] N) where
  toFun g := (e.symm.trans (a g)).trans e
  map_one' := by ext x; simp
  map_mul' := by intro g h; ext x; simp

theorem nodouble (P : RootDatum ι X Y) [P.IsReduced] (i j : ι)
    (h : P.root j = (2:ℤ) • P.root i) : False := by
  have hn : ¬ LinearIndependent ℤ ![P.root j, P.root i] := by
    rw [LinearIndependent.pair_iff]
    intro hi
    have hh := hi 1 (-2) (by rw [h,one_smul,neg_smul,add_neg_cancel])
    exact one_ne_zero hh.1
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) j i hn with he|he
  · have v := congrArg (fun x => P.toLinearMap x (P.coroot i)) (h.symm.trans he)
    norm_num [P.root_coroot_two] at v
  · have v := congrArg (fun x => P.toLinearMap x (P.coroot i)) (h.symm.trans he)
    norm_num [P.root_coroot_two] at v

theorem coordinateDatum (R : FiniteRootDatum ι X Y) [R.datum.IsReduced]
    (h : Y) (a : Γ →* (X ≃ₗ[ℤ] X)) (b : Γ →* (Y ≃ₗ[ℤ] Y))
    (regular : ∀ i, R.datum.toLinearMap (R.datum.root i) h ≠ 0)
    (dual : ∀ g x y, R.datum.toLinearMap (a g x) (b g y) = R.datum.toLinearMap x y)
    (stable : ∀ g i, ∃ j, a g (R.datum.root i) = R.datum.root j ∧
      b g (R.datum.coroot i) = R.datum.coroot j)
    (fixed : ∀ g, b g h = h) (finite : Set.Finite (Set.range a))
    (op : IsOpen (a.ker : Set Γ)) :
    ∃ (r : ℕ) (e : X ≃ₗ[ℤ] (Fin r → ℤ)) (f : Y ≃ₗ[ℤ] (Fin r → ℤ))
      (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))),
    let pair := fun x y : Fin r → ℤ => ∑ i, x i * y i
    let α := transportLattice e a
    let β := transportLattice f b
    (∀ x y, pair (e x) (f y) = R.datum.toLinearMap x y) ∧
    (∀ d, d ∈ D ↔ ∃ i, (e (R.datum.root i),f (R.datum.coroot i)) = d) ∧
    (∀ d∈D,pair d.1 d.2=2) ∧
    (∀ d∈D,∀ z∈D,(d.1=z.1 ∨ d.2=z.2) → d=z) ∧
    (∀ d∈D,∀ z∈D,
      (z.1 - pair z.1 d.2 • d.1,z.2 - pair d.1 z.2 • d.2)∈D) ∧
    (∀ d∈D,∀ z∈D,z.1 ≠ (2:ℤ) • d.1 ∧ z.2 ≠ (2:ℤ) • d.2) ∧
    (∀ d∈D,pair d.1 (f h)≠0) ∧
    (∀ g:Γ,∀ x y,pair (α g x) (β g y)=pair x y) ∧
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) ∧
    (∀ g:Γ,β g (f h)=f h) ∧
    Set.Finite (Set.range α) ∧ IsOpen (α.ker:Set Γ) := by
  classical
  letI := R.indices
  letI : Module.IsReflexive ℤ X := .of_isPerfPair R.datum.toLinearMap
  letI : Module.IsReflexive ℤ Y := .of_isPerfPair R.datum.flip.toLinearMap
  obtain ⟨r,e,f,hp⟩ := chooseLattices R
  let v := fun i => (e (R.datum.root i),f (R.datum.coroot i))
  let D := Finset.univ.image v
  have mem (d) : d ∈ D ↔ ∃ i, v i = d := by simp [D]
  refine ⟨r,e,f,D,hp,mem,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨i,rfl⟩ := (mem _).mp hd
    exact (hp _ _).trans (R.datum.root_coroot_two i)
  · intro d hd z hz eq
    obtain ⟨i,rfl⟩ := (mem _).mp hd
    obtain ⟨j,rfl⟩ := (mem _).mp hz
    have ij : i = j := eq.elim (fun t => R.datum.root.injective (e.injective t))
      (fun t => R.datum.coroot.injective (f.injective t))
    rw [ij]
  · intro d hd z hz
    obtain ⟨i,rfl⟩ := (mem _).mp hd
    obtain ⟨j,rfl⟩ := (mem _).mp hz
    apply (mem _).mpr
    refine ⟨R.datum.reflectionPerm i j,?_⟩
    simp only [v,← R.datum.reflectionPerm_root,← R.datum.reflectionPerm_coroot,map_sub,map_smul,hp]
  · intro d hd z hz
    obtain ⟨i,rfl⟩ := (mem _).mp hd
    obtain ⟨j,rfl⟩ := (mem _).mp hz
    constructor
    · intro eq
      have ht : R.datum.root j = (2:ℤ) • R.datum.root i :=
        e.injective (eq.trans (map_smul e _ _).symm)
      exact nodouble R.datum i j ht
    · intro eq
      have ht : R.datum.coroot j = (2:ℤ) • R.datum.coroot i :=
        f.injective (eq.trans (map_smul f _ _).symm)
      exact nodouble R.datum.flip i j ht
  · intro d hd
    obtain ⟨i,rfl⟩ := (mem _).mp hd
    exact (hp _ _).trans_ne (regular i)
  · intro g x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    simpa [transportLattice,hp] using (hp (a g x) (b g y)).trans ((dual g x y).trans (hp x y).symm)
  · intro g d hd
    obtain ⟨i,rfl⟩ := (mem _).mp hd
    obtain ⟨j,hx,hy⟩ := stable g i
    exact (mem _).mpr ⟨j, by simp [v,transportLattice,hx,hy]⟩
  · intro g
    simp [transportLattice,fixed]
  · exact (finite.image (fun z => (e.symm.trans z).trans e)).subset
      (by rintro _ ⟨g,rfl⟩; exact ⟨a g,⟨g,rfl⟩,rfl⟩)
  · have he : (↑(transportLattice e a).ker : Set Γ) = a.ker := by
      ext g
      simp only [SetLike.mem_coe,MonoidHom.mem_ker]
      constructor
      · intro he
        ext x
        apply e.injective
        simpa [transportLattice] using DFunLike.congr_fun he (e x)
      · intro he
        ext x
        simp [transportLattice,he]
    rw [he]
    exact op
#print axioms coordinateDatum
end
end LiuGlobalTransfer
