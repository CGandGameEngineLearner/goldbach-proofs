import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.SimpleModule.Basic

namespace Liuxiv.SimpleSubquotientDirectSum

/-- A module `V` is a subquotient of `M` if it is a quotient of an `R`-submodule of `M`. -/
def IsSubquotient (R : Type*) [Ring R] (V M : Type*) [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ (U : Submodule R M) (q : U →ₗ[R] V), Function.Surjective q

/-- Subquotient relation is transitive. -/
theorem isSubquotient_trans {R : Type*} [Ring R]
    {V M N : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hVM : IsSubquotient R V M) (hMN : IsSubquotient R M N) :
    IsSubquotient R V N := by
  rcases hVM with ⟨U, q, hq⟩
  rcases hMN with ⟨W, p, hp⟩
  let W' : Submodule R W := U.comap p
  let p' : W' →ₗ[R] U :=
    { toFun := fun x => ⟨p x.1, x.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro r x
        apply Subtype.ext
        simp }
  have hp' : Function.Surjective p' := by
    intro u
    obtain ⟨w, hw⟩ := hp u.1
    have hw' : w ∈ W' := by
      change p w ∈ U
      rw [hw]
      exact u.2
    refine ⟨⟨w, hw'⟩, ?_⟩
    apply Subtype.ext
    exact hw
  let g : W' →ₗ[R] V := q.comp p'
  have hg : Function.Surjective g := hq.comp hp'
  let embed : W' →ₗ[R] N := W.subtype.comp W'.subtype
  have hemb_inj : Function.Injective embed := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact hxy
  let e : W' ≃ₗ[R] LinearMap.range embed :=
    LinearEquiv.ofBijective embed.rangeRestrict (by
      constructor
      · intro x y hxy
        exact hemb_inj (congrArg (fun z : LinearMap.range embed => (z : N)) hxy)
      · intro y
        rcases y with ⟨n, hn⟩
        rcases hn with ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx⟩)
  refine ⟨LinearMap.range embed, g.comp e.symm.toLinearMap, ?_⟩
  exact hg.comp e.symm.surjective

/-- Every nonzero element generates a cyclic submodule with a simple quotient that keeps the
generator nonzero. -/
theorem exists_simple_quotient_of_ne_zero {R : Type*} [Ring R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (s : M) (hs : s ≠ 0) :
    ∃ N : Submodule R (Submodule.span R ({s} : Set M)),
      IsSimpleModule R (Submodule.span R ({s} : Set M) ⧸ N) ∧
      Submodule.Quotient.mk (p := N)
        ⟨s, Submodule.mem_span_singleton_self s⟩ ≠ 0 := by
  let C : Submodule R M := Submodule.span R ({s} : Set M)
  let sC : C := ⟨s, Submodule.mem_span_singleton_self s⟩
  have : Module.Finite R C := Module.Finite.span_singleton (R := R) (M := M) s
  have hbot : (⊥ : Submodule R C) ≠ ⊤ := by
    intro htop
    have hs_bot : sC ∈ (⊥ : Submodule R C) := by
      rw [htop]
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at hs_bot
    exact hs (congrArg Subtype.val hs_bot)
  rcases IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R C) with htop | ⟨N, hNcoat, -⟩
  · exact (hbot htop).elim
  · refine ⟨N, isSimpleModule_iff_isCoatom.mpr hNcoat, ?_⟩
    intro hzero
    have hsN : sC ∈ N := (Submodule.Quotient.mk_eq_zero (p := N)).mp hzero
    have hNtop : N = ⊤ := by
      apply top_unique
      intro x _
      have hxC : x.1 ∈ Submodule.span R ({s} : Set M) := x.2
      obtain ⟨r, hr⟩ :=
        (Submodule.mem_span_singleton (R := R) (x := x.1) (y := s)).mp hxC
      have hxs : x = r • sC := by
        apply Subtype.ext
        exact hr.symm
      rw [hxs]
      exact N.smul_mem r hsN
    exact hNcoat.1 hNtop

/-- Quotient maps preserve zero annihilation: if `r • s = 0`, then `r • mk s = 0`. -/
theorem quotient_mk_smul_eq_zero {R : Type*} [Ring R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (N : Submodule R M) {s : M} {r : R} (h : r • s = 0) :
    r • (Submodule.Quotient.mk (p := N) s : M ⧸ N) = 0 := by
  rw [← Submodule.Quotient.mk_smul (p := N) r s, h]
  rfl

/-- Quotient maps preserve scalar eigenvalue relations under a scalar tower `k`-`R`-module
structure. -/
theorem quotient_mk_smul_eq_smul {R : Type*} [Ring R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {k : Type*} [CommRing k] [SMul k R] [Module k M] [IsScalarTower k R M]
    (N : Submodule R M) {s : M} {r : R} {c : k} (h : r • s = c • s) :
    r • (Submodule.Quotient.mk (p := N) s : M ⧸ N) =
      c • (Submodule.Quotient.mk (p := N) s : M ⧸ N) := by
  rw [← Submodule.Quotient.mk_smul (p := N) r s,
    ← Submodule.Quotient.mk_smul (p := N) c s, h]

/-- Algebra special case of scalar eigenvalue preservation on any `R`-quotient. -/
theorem quotient_mk_smul_eq_smul_of_algebra {R : Type*} [Ring R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {k : Type*} [CommRing k] [Algebra k R] [Module k M] [IsScalarTower k R M]
    (N : Submodule R M) {s : M} {r : R} {c : k} (h : r • s = c • s) :
    r • (Submodule.Quotient.mk (p := N) s : M ⧸ N) =
      c • (Submodule.Quotient.mk (p := N) s : M ⧸ N) :=
  quotient_mk_smul_eq_smul (R := R) (M := M) (k := k) N h

/-- A simple module that is a subquotient of a finite product is a subquotient of one factor. -/
theorem simple_isSubquotient_pi {R : Type*} [Ring R]
    {n : ℕ} {M : Fin n → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {V : Type*} [AddCommGroup V] [Module R V] [IsSimpleModule R V]
    (h : IsSubquotient R V (∀ i : Fin n, M i)) :
    ∃ j : Fin n, IsSubquotient R V (M j) := by
  induction n generalizing V with
  | zero =>
      rcases h with ⟨U, q, hq⟩
      have : Subsingleton (∀ i : Fin 0, M i) := inferInstance
      have : Subsingleton U := inferInstance
      have hsub : Subsingleton V := ⟨fun a b => by
        obtain ⟨u, hu⟩ := hq a
        obtain ⟨w, hw⟩ := hq b
        rw [← hu, ← hw]
        congr 1
        exact Subsingleton.elim u w⟩
      obtain ⟨a, b, hne⟩ := (IsSimpleModule.nontrivial R V).exists_pair_ne
      exact (hne (Subsingleton.elim a b)).elim
  | succ m ih =>
      rcases h with ⟨U, q, hq⟩
      let projLast : U →ₗ[R] M (Fin.last m) :=
        { toFun := fun u => u.1 (Fin.last m)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let L : Submodule R U := LinearMap.ker projLast
      by_cases hzero : ∀ u : L, q u.1 = 0
      · have hker : LinearMap.ker projLast ≤ LinearMap.ker q := by
          intro u hu
          exact hzero ⟨u, hu⟩
        let q' : (U ⧸ LinearMap.ker projLast) →ₗ[R] V :=
          (LinearMap.ker projLast).liftQ q hker
        have hq' : Function.Surjective q' := by
          intro v
          obtain ⟨u, hu⟩ := hq v
          refine ⟨Submodule.Quotient.mk u, ?_⟩
          simpa [q'] using hu
        let e : (U ⧸ LinearMap.ker projLast) ≃ₗ[R] LinearMap.range projLast :=
          projLast.quotKerEquivRange
        refine ⟨Fin.last m, ⟨LinearMap.range projLast, q'.comp e.symm.toLinearMap, ?_⟩⟩
        exact hq'.comp e.symm.surjective
      · let qL : L →ₗ[R] V := q.comp L.subtype
        have hqLne : qL ≠ 0 := by
          intro hqL
          apply hzero
          intro u
          have hu := LinearMap.congr_fun hqL u
          simpa [qL] using hu
        have hqLsurj : Function.Surjective qL := by
          rw [← LinearMap.range_eq_top]
          exact (eq_bot_or_eq_top (LinearMap.range qL)).resolve_left
            (fun hbot => hqLne (LinearMap.range_eq_bot.mp hbot))
        let P' := ∀ i : Fin m, M i.castSucc
        let dropP : (∀ i : Fin (m + 1), M i) →ₗ[R] P' :=
          { toFun := fun x i => x i.castSucc
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let dropL : L →ₗ[R] P' := dropP.comp (U.subtype.comp L.subtype)
        have hdropL_inj : Function.Injective dropL := by
          intro x y hxy
          apply Subtype.ext
          apply Subtype.ext
          funext i
          obtain ⟨j, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
          · have hij := congrFun hxy j
            simpa [dropL, dropP] using hij
          · have hx : projLast x.1 = 0 := x.2
            have hy : projLast y.1 = 0 := y.2
            exact hx.trans hy.symm
        let eL : L ≃ₗ[R] LinearMap.range dropL :=
          LinearEquiv.ofBijective dropL.rangeRestrict (by
            constructor
            · intro x y hxy
              exact hdropL_inj
                (congrArg (fun z : LinearMap.range dropL => (z : P')) hxy)
            · intro y
              rcases y with ⟨p', hp'⟩
              rcases hp' with ⟨x, hx⟩
              exact ⟨x, Subtype.ext hx⟩)
        let qForP' : LinearMap.range dropL →ₗ[R] V := qL.comp eL.symm.toLinearMap
        have hqForP' : Function.Surjective qForP' := hqLsurj.comp eL.symm.surjective
        have h' : IsSubquotient R V (∀ i : Fin m, M i.castSucc) :=
          ⟨LinearMap.range dropL, qForP', hqForP'⟩
        obtain ⟨j, hj⟩ := ih h'
        exact ⟨j.castSucc, hj⟩

/-- A simple module that is a subquotient of a finite power is a subquotient of the base
module; the case `n = 0` is ruled out by nontriviality of simple modules. -/
theorem simple_isSubquotient_fin_pow {R : Type*} [Ring R]
    {n : ℕ} {B V : Type*}
    [AddCommGroup B] [Module R B]
    [AddCommGroup V] [Module R V] [IsSimpleModule R V]
    (h : IsSubquotient R V (Fin n → B)) :
    IsSubquotient R V B := by
  obtain ⟨j, hj⟩ := simple_isSubquotient_pi (R := R) (n := n) (M := fun _ : Fin n => B) h
  exact hj

/-- Reflexivity witness for the subquotient relation. -/
theorem isSubquotient_self (R : Type*) [Ring R] (V : Type*)
    [AddCommGroup V] [Module R V] : IsSubquotient R V V :=
  ⟨⊤, Submodule.topEquiv.toLinearMap, Submodule.topEquiv.surjective⟩

/-- Nonempty one-dimensional validation instance over the rationals. -/
theorem rat_simple_and_subquotient :
    IsSimpleModule ℚ ℚ ∧ IsSubquotient ℚ ℚ ℚ :=
  ⟨inferInstance, isSubquotient_self ℚ ℚ⟩

end Liuxiv.SimpleSubquotientDirectSum
