import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Basis.Basic

noncomputable section
namespace Liuxiv.PermutationCenterQuotient
open scoped TensorProduct

variable {G C I L : Type} [Group G] [AddCommGroup C] [AddCommGroup L]

open AddMonoidAlgebra

/- Jihao Liu, 2612.0205v1, proof of Theorem 4.3 on pp. 31–32.
The construction in T000287 uses one free orbit for each generator.
The argument on coordinate rings works over every commutative ring. -/

private theorem monoImage {R : Type} [CommRing R] (f : L →+ C) (x : L) (r : R) :
    mapDomainRingHom R f (single x r) = single (f x) r := by
  rw [mapDomainRingHom_apply, mapDomain_single]

private theorem ontoRing (R : Type) [CommRing R] (f : L →+ C)
    (hf : Function.Surjective f) : Function.Surjective (mapDomainRingHom R f) := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | single c r =>
    obtain ⟨x, rfl⟩ := hf c
    exact ⟨single x r, monoImage _ _ _⟩

theorem cover [Finite G] [Finite C] [Finite I] (ρ : G →* AddMonoid.End C) (s : I → C)
    (gen : AddSubgroup.closure (Set.range s) = ⊤) :
    ∃ b : FreeAbelianGroup (G × I) →+ C, Function.Surjective b ∧
      (∀ g i, b (FreeAbelianGroup.of (g,i)) = ρ g (s i)) ∧
      (∀ g x, b (FreeAbelianGroup.map (fun t : G × I => (g*t.1,t.2)) x) = ρ g (b x)) ∧
      ∀ (R : Type) [CommRing R], Function.Surjective (AddMonoidAlgebra.mapDomainRingHom R b) := by
  let b := FreeAbelianGroup.lift (fun t : G × I => ρ t.1 (s t.2))
  have hb (g : G) (i : I) : b (FreeAbelianGroup.of (g,i)) = ρ g (s i) :=
    FreeAbelianGroup.lift_apply_of _ _
  have hsur : Function.Surjective b := by
    apply AddMonoidHom.range_eq_top.mp
    apply top_unique
    rw [← gen, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeAbelianGroup.of (1, i), by rw [hb, map_one]; rfl⟩
  refine ⟨b, hsur, hb, ?_, fun R _ => ontoRing R b hsur⟩
  intro g x
  have he : b.comp (FreeAbelianGroup.map (fun t : G × I => (g*t.1,t.2))) =
      (ρ g).comp b := by
    apply FreeAbelianGroup.lift_ext
    rintro ⟨h, i⟩
    change b (FreeAbelianGroup.map (fun t : G × I => (g*t.1,t.2))
      (FreeAbelianGroup.of (h, i))) = ρ g (b (FreeAbelianGroup.of (h, i)))
    rw [FreeAbelianGroup.map_of_apply, hb, hb, map_mul]
    rfl
  exact DFunLike.congr_fun he x

variable (R : Type) [CommRing R] (f : L →+ C)

private abbrev inc := mapDomainRingHom R f.ker.subtype
private abbrev diag := mapDomainRingHom R ((AddMonoidHom.id L).prod f)
private abbrev plain := mapDomainRingHom R ((AddMonoidHom.id L).prod (0 : L →+ C))

private theorem incInj : Function.Injective (inc R f) :=
  mapDomain_injective (f := ⇑f.ker.subtype) (fun _ _ h => Subtype.ext h)

private theorem compatible (a : AddMonoidAlgebra R f.ker) :
    diag R f (inc R f a) = plain R (L := L) (C := C) (inc R f a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u r =>
    unfold diag inc plain
    rw [monoImage, monoImage, monoImage]
    change single (u.val, f u.val) r = single (u.val, (0 : C)) r
    rw [show f u.val = 0 from u.property]

/- Equality of the two images forces every nonzero coefficient to be
supported on the kernel. This never requires a nonzero scalar to be a unit. -/
private theorem invariant (x : AddMonoidAlgebra R L) :
    diag R f x = plain R (L := L) (C := C) x ↔
      ∃! a : AddMonoidAlgebra R f.ker, inc R f a = x := by
  constructor
  · intro hx
    have hs : (x.coeff.support : Set L) ⊆ Set.range (⇑f.ker.subtype) := by
      intro l hl
      have hn : x.coeff l ≠ 0 := Finsupp.mem_support_iff.mp hl
      suffices h : f l = 0 from ⟨⟨l, h⟩, rfl⟩
      by_contra h
      let g := (AddMonoidHom.id L).prod f
      let j := (AddMonoidHom.id L).prod (0 : L →+ C)
      have hg : Function.Injective g := fun _ _ e => congrArg Prod.fst e
      have hmiss : g l ∉ Set.range j := by
        rintro ⟨y, hy⟩
        exact h (congrArg Prod.snd hy.symm)
      have he := congrArg (fun z => z.coeff (g l)) hx
      change Finsupp.mapDomain g x.coeff (g l) = Finsupp.mapDomain j x.coeff (g l) at he
      rw [Finsupp.mapDomain_apply_of_injective hg, Finsupp.mapDomain_of_notMem_range _ _ hmiss] at he
      exact hn he
    have hi : Function.Injective f.ker.subtype := fun _ _ e => Subtype.ext e
    have he : inc R f (comapDomain f.ker.subtype hi x) = x :=
      mapDomain_comapDomain hs hi
    exact ⟨_, he, fun y hy => incInj R f (hy.trans he.symm)⟩
  · rintro ⟨a, rfl, _⟩
    exact compatible R f a

/- Extract the coefficients along the translate of the kernel by l. -/
private def extract (l : L) : AddMonoidAlgebra R L →+ AddMonoidAlgebra R f.ker :=
  comapDomainAddMonoidHom (fun u : f.ker => u.val + l)
    (fun _ _ h => Subtype.ext (add_right_cancel h))

private theorem extractSelf (l : L) (a : AddMonoidAlgebra R f.ker) :
    extract R f l (inc R f a * single l 1) = a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul, map_zero]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb]
  | single u r =>
    rw [inc, monoImage, single_mul_single, mul_one]
    exact comapDomain_single_map (fun v : f.ker => v.val + l)
      (fun _ _ h => Subtype.ext (add_right_cancel h)) u r

private theorem extractOther {x y : L} (hne : f y ≠ f x) (a : AddMonoidAlgebra R f.ker) :
    extract R f x (inc R f a * single y 1) = 0 := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul, map_zero]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, zero_add]
  | single u r =>
    rw [inc, monoImage, single_mul_single]
    have hn : u.val + y ∉ Set.range (fun v : f.ker => v.val + x) := by
      rintro ⟨v, hv⟩
      have he : f (u.val + y) = f (v.val + x) := congrArg f hv.symm
      rw [map_add, map_add, show f u.val = 0 from u.property,
        show f v.val = 0 from v.property, zero_add, zero_add] at he
      exact hne he
    exact comapDomain_single_of_notMem_range hn
      (fun _ _ h => Subtype.ext (add_right_cancel h))

private theorem cosetBasis (s : C → L) (hs : Function.RightInverse s f) :
    letI : Algebra (AddMonoidAlgebra R f.ker) (AddMonoidAlgebra R L) := (inc R f).toAlgebra
    ∃ b : Module.Basis C (AddMonoidAlgebra R f.ker) (AddMonoidAlgebra R L),
      ∀ c, b c = single (s c) (1 : R) := by
  let _ : Algebra (AddMonoidAlgebra R f.ker) (AddMonoidAlgebra R L) := (inc R f).toAlgebra
  let A := AddMonoidAlgebra R f.ker
  let v := fun c => single (s c) (1 : R)
  have li : LinearIndependent A v := by
    apply linearIndependent_iff'.mpr
    intro t g hg c hc
    have h := congrArg (extract R f (s c)) hg
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem c hc] at h
    · rw [Algebra.smul_def] at h
      exact (extractSelf R f (s c) (g c)).symm.trans h
    · intro d _ hd
      rw [Algebra.smul_def]
      exact extractOther R f (x := s c) (y := s d) (by rw [hs d, hs c]; exact hd) (g d)
  have sp : ⊤ ≤ Submodule.span A (Set.range v) := by
    intro x hx
    clear hx
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | single l r =>
      let u : f.ker := ⟨l - s (f l), by
        change f (l - s (f l)) = 0
        rw [map_sub, hs (f l), sub_self]⟩
      have hb : v (f l) ∈ Submodule.span A (Set.range v) :=
        Submodule.subset_span ⟨_, rfl⟩
      have he : single u r • v (f l) = single l r := by
        rw [Algebra.smul_def]
        change inc R f (single u r) * single (s (f l)) 1 = _
        rw [inc, monoImage, single_mul_single, mul_one]
        exact congrArg (fun x => single x r) (sub_add_cancel l (s (f l)))
      rw [← he]
      exact Submodule.smul_mem _ _ hb
  exact ⟨Module.Basis.mk li sp, Module.Basis.mk_apply li sp⟩

/- The two ring maps agree on the base, so their product descends to
the balanced tensor product. -/
private theorem comparisonMap {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    [Algebra A B] (j δ : B →+* D)
    (h : ∀ a : A, δ (algebraMap A B a) = j (algebraMap A B a)) :
    ∃ e : B ⊗[A] B →+* D, ∀ x y : B, e (x ⊗ₜ[A] y) = j x * δ y := by
  let _ : Algebra A D := (j.comp (algebraMap A B)).toAlgebra
  let p : B →ₐ[A] D := { j with commutes' := fun _ => rfl }
  let q : B →ₐ[A] D := { δ with commutes' := h }
  let e := Algebra.TensorProduct.lift p q (fun a b => mul_comm _ _)
  exact ⟨e.toRingHom, fun x y => Algebra.TensorProduct.lift_tmul p q _ x y⟩

/- The inverse is specified additively on the monomials. -/
private theorem fromSingles {N W : Type} [AddCommGroup W]
    (b : N → R →+ W) :
    ∃ u : AddMonoidAlgebra R N →+ W, ∀ n r, u (single n r) = b n r := by
  let u := (Finsupp.liftAddHom b).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := R) (M := N)).toAddMonoidHom
  refine ⟨u, fun n r => ?_⟩
  change Finsupp.liftAddHom b (single n r).coeff = _
  rw [coeff_single, Finsupp.liftAddHom_apply_single]

private theorem balanced (s : C → L) (hs : Function.RightInverse s f)
    (x y : L) (a b : R) :
    let A := AddMonoidAlgebra R f.ker
    let B := AddMonoidAlgebra R L
    letI : Algebra A B := (inc R f).toAlgebra
    single (x + y - s (f y)) (a * b) ⊗ₜ[A] single (s (f y)) (1 : R) =
      single x a ⊗ₜ[A] single y b := by
  let _ : Algebra (AddMonoidAlgebra R f.ker) (AddMonoidAlgebra R L) := (inc R f).toAlgebra
  let u : f.ker := ⟨y - s (f y), by
    change f (y - s (f y)) = 0
    rw [map_sub, hs (f y), sub_self]⟩
  have hx : single u b • single x a = single (x + y - s (f y)) (a * b) := by
    rw [Algebra.smul_def]
    change inc R f (single u b) * single x a = _
    rw [inc, monoImage, single_mul_single, mul_comm b a]
    change single (y - s (f y) + x) (a * b) = _
    rw [add_comm _ x, ← add_sub_assoc]
  have hy : single u b • single (s (f y)) (1 : R) = single y b := by
    rw [Algebra.smul_def]
    change inc R f (single u b) * single (s (f y)) 1 = _
    rw [inc, monoImage, single_mul_single, mul_one]
    exact congrArg (fun l => single l b) (sub_add_cancel y (s (f y)))
  rw [← hx, ← hy]
  exact TensorProduct.smul_tmul (R := AddMonoidAlgebra R f.ker) (single u b) _ _

private theorem tensorIso (s : C → L) (hs : Function.RightInverse s f) :
    let A := AddMonoidAlgebra R f.ker
    let B := AddMonoidAlgebra R L
    letI : Algebra A B := (inc R f).toAlgebra
    ∃ e : (B ⊗[A] B) ≃+* AddMonoidAlgebra R (L × C),
      ∀ x y : B, e (x ⊗ₜ[A] y) = plain R (C := C) x * diag R f y := by
  intro A B
  let _ : Algebra A B := (inc R f).toAlgebra
  obtain ⟨e, he⟩ := comparisonMap (A := A) (plain R (L := L) (C := C))
    (diag R f) (compatible R f)
  have hm (x y : L) (a b : R) :
      e (single x a ⊗ₜ[A] single y b) = single (x + y, f y) (a * b) := by
    rw [he, plain, diag, monoImage, monoImage, single_mul_single]
    change single (x + y, (0 : C) + f y) (a * b) = _
    rw [zero_add]
  let back (t : L × C) : R →+ B ⊗[A] B :=
    { toFun := fun r => single (t.1 - s t.2) r ⊗ₜ[A] single (s t.2) 1
      map_zero' := by rw [single_zero, TensorProduct.zero_tmul]
      map_add' := fun a b => by rw [single_add, TensorProduct.add_tmul] }
  obtain ⟨u, hu⟩ := fromSingles R back
  have hu' (l : L) (c : C) (r : R) : u (single (l, c) r) =
      single (l - s c) r ⊗ₜ[A] single (s c) (1 : R) := hu _ _
  have right : Function.RightInverse u e := by
    intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single t r =>
      obtain ⟨l,c⟩ := t
      rw [hu', hm, sub_add_cancel, hs c, mul_one]
  have left : Function.LeftInverse u e := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
      | add x x' hx hx' => rw [TensorProduct.add_tmul, map_add, map_add, hx, hx']
      | single l a =>
        induction y using AddMonoidAlgebra.induction_linear with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, map_add, hy, hy']
        | single m b =>
          rw [hm, hu']
          exact balanced R f s hs l m a b
  exact ⟨RingEquiv.ofBijective e ⟨left.injective, right.surjective⟩, he⟩

theorem quotient [Finite C] (R : Type) [CommRing R] (f : L →+ C)
    (hf : Function.Surjective f) :
    let A := AddMonoidAlgebra R f.ker
    let B := AddMonoidAlgebra R L
    let ι : A →+* B := AddMonoidAlgebra.mapDomainRingHom R f.ker.subtype
    let δ := AddMonoidAlgebra.mapDomainRingHom R ((AddMonoidHom.id L).prod f)
    let j := AddMonoidAlgebra.mapDomainRingHom R ((AddMonoidHom.id L).prod (0 : L →+ C))
    letI : Algebra A B := ι.toAlgebra
    Function.Injective ι ∧ (∀ x : B, δ x = j x ↔ ∃! a : A, ι a = x) ∧
    (∀ s : C → L, Function.RightInverse s f →
      ∃ b : Module.Basis C A B, ∀ c, b c = AddMonoidAlgebra.single (s c) (1 : R)) ∧
    ∃ e : (B ⊗[A] B) ≃+* AddMonoidAlgebra R (L × C),
      ∀ x y : B, e (x ⊗ₜ[A] y) = j x * δ y := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  exact ⟨incInj R f, invariant R f, cosetBasis R f, tensorIso R f s hs⟩

end Liuxiv.PermutationCenterQuotient
end
