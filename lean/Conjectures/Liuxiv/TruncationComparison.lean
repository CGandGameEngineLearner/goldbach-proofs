import Mathlib.Algebra.Colimit.Module
import Mathlib.Topology.Compactness.Compact

/-! Comparison of two directed open exhaustions by quasi-compact stages.
The functor on inclusions is arbitrary. The operator bounds may move in either direction. -/

noncomputable section
namespace Liuxiv.TruncationComparison
open scoped Classical
open Module

variable {k X I J : Type} [Field k] [TopologicalSpace X] [Preorder I] [Preorder J]
    [Nonempty I] [Nonempty J] [IsDirectedOrder I] [IsDirectedOrder J]
    (F : Set X → Type) [∀ Z, AddCommGroup (F Z)] [∀ Z, Module k (F Z)]
    (f : ∀ Z Z' : Set X, Z ⊆ Z' → F Z →ₗ[k] F Z')
    (U : I →o Set X) (V : J →o Set X)

def exhaust : Prop :=
  (∀ i, IsOpen (U i) ∧ IsCompact (U i)) ∧ (⋃ i, U i) = Set.univ

abbrev arrows (i j : I) (h : i ≤ j) := f (U i) (U j) (U.monotone h)

abbrev Limit := Module.DirectLimit (fun i => F (U i)) (arrows F f U)

abbrev into (i : I) : F (U i) →ₗ[k] Limit F f U :=
  Module.DirectLimit.of k I (fun i => F (U i)) (arrows F f U) i

def same (i : I) (j : J) (x : F (U i)) (y : F (V j)) : Prop :=
  ∃ (Z : Set X) (_ : IsCompact Z) (_ : IsOpen Z) (a : U i ⊆ Z) (b : V j ⊆ Z),
    f _ _ a x = f _ _ b y

private theorem covers (hu : exhaust U) {Z : Set X} (hz : IsCompact Z) :
    ∃ i, Z ⊆ U i :=
  hz.elim_directed_cover U (fun i => (hu.1 i).1)
    (by rw [hu.2]; exact Set.subset_univ _) U.monotone.directed_le

variable (compF : ∀ A B C (h : A ⊆ B) (l : B ⊆ C),
  (f B C l).comp (f A B h) = f A C (h.trans l))

omit [TopologicalSpace X] in
include compF in
private theorem step {A B C : Set X} (h : A ⊆ B) (l : B ⊆ C) (x : F A) :
    f B C l (f A B h x) = f A C (h.trans l) x :=
  DFunLike.congr_fun (compF A B C h l) x

omit [Nonempty I] [IsDirectedOrder I] [TopologicalSpace X] in
include compF in
private theorem toStage {Z : Set X} {i j : I} (h : Z ⊆ U i) (l : i ≤ j) (x : F Z) :
    into F f U i (f _ _ h x) = into F f U j (f _ _ (h.trans (U.monotone l)) x) := by
  rw [← step F f compF h (U.monotone l)]
  exact (Module.DirectLimit.of_f (G := fun i => F (U i)) (f := arrows F f U)
    (hij := l) (x := f _ _ h x)).symm

omit [Nonempty I] [TopologicalSpace X] in
include compF in
private theorem independent {Z : Set X} {i j : I} (h : Z ⊆ U i) (l : Z ⊆ U j) (x : F Z) :
    into F f U i (f _ _ h x) = into F f U j (f _ _ l x) := by
  obtain ⟨m, hi, hj⟩ := exists_ge_ge i j
  exact (toStage F f U compF h hi x).trans (toStage F f U compF l hj x).symm

omit [Nonempty I] [IsDirectedOrder I] [Nonempty J] [TopologicalSpace X] in
include compF in
private theorem crossLift (hUV : ∀ i, ∃ j, U i ⊆ V j) :
    ∃ g : Limit F f U →ₗ[k] Limit F f V,
      ∀ i j (h : U i ⊆ V j) x, g (into F f U i x) = into F f V j (f _ _ h x) := by
  choose a ha using hUV
  let w := fun i => (into F f V (a i)).comp (f _ _ (ha i))
  have hw : ∀ i j (l : i ≤ j) x, w j (arrows F f U i j l x) = w i x := by
    intro i j l x
    change into F f V (a j) (f _ _ (ha j) (f _ _ (U.monotone l) x)) = _
    rw [step F f compF]
    exact independent F f V compF _ (ha i) x
  refine ⟨Module.DirectLimit.lift k I (fun i => F (U i)) (arrows F f U) w hw, ?_⟩
  intro i j h x
  exact (Module.DirectLimit.lift_of w hw x).trans (independent F f V compF (ha i) h x)

variable (idF : ∀ Z, f Z Z (Set.Subset.refl Z) = LinearMap.id)

omit [Nonempty I] [Nonempty J] [IsDirectedOrder J] [TopologicalSpace X] in
include idF compF in
private theorem inverse (hUV : ∀ i, ∃ j, U i ⊆ V j) (hVU : ∀ j, ∃ i, V j ⊆ U i)
    (g : Limit F f U →ₗ[k] Limit F f V) (r : Limit F f V →ₗ[k] Limit F f U)
    (hg : ∀ i j (h : U i ⊆ V j) x, g (into F f U i x) = into F f V j (f _ _ h x))
    (hr : ∀ j i (h : V j ⊆ U i) y, r (into F f V j y) = into F f U i (f _ _ h y)) :
    r.comp g = LinearMap.id := by
  apply Module.DirectLimit.hom_ext
  intro i
  apply LinearMap.ext
  intro x
  obtain ⟨j, a⟩ := hUV i
  obtain ⟨m, b⟩ := hVU j
  change r (g (into F f U i x)) = into F f U i x
  rw [hg i j a, hr j m b, step F f compF, independent F f U compF (a.trans b)
    (show U i ⊆ U i from Set.Subset.refl _), idF]
  rfl

omit [Nonempty I] [IsDirectedOrder I] in
include idF compF in
private theorem criterion (hu : exhaust U) (hv : exhaust V)
    (e : Limit F f U ≃ₗ[k] Limit F f V)
    (he : ∀ i j (h : U i ⊆ V j) x, e (into F f U i x) = into F f V j (f _ _ h x))
    (i : I) (j : J) (x : F (U i)) (y : F (V j)) :
    e (into F f U i x) = into F f V j y ↔ same F f U V i j x y := by
  have : DirectedSystem (fun j => F (V j)) (fun ⦃a b⦄ l => ⇑(arrows F f V a b l)) := {
    map_self := by
      intro a z
      exact DFunLike.congr_fun (idF (V a)) z
    map_map := by
      intro c b a hab hbc z
      exact step F f compF (V.monotone hab) (V.monotone hbc) z }
  constructor
  · intro h
    obtain ⟨s, hs⟩ := covers V hv (hu.1 i).2
    obtain ⟨m, hm, hj⟩ := exists_ge_ge s j
    let a : U i ⊆ V m := hs.trans (V.monotone hm)
    have eq : into F f V m (f _ _ a x) = into F f V m (arrows F f V j m hj y) := by
      rw [← he i m a, h]
      exact (Module.DirectLimit.of_f (G := fun j => F (V j)) (f := arrows F f V)
        (hij := hj) (x := y)).symm
    obtain ⟨n, l, hn⟩ := Module.DirectLimit.exists_eq_of_of_eq eq
    refine ⟨V n, (hv.1 n).2, (hv.1 n).1, a.trans (V.monotone l),
      (V.monotone hj).trans (V.monotone l), ?_⟩
    rw [← step F f compF a (V.monotone l), ← step F f compF (V.monotone hj) (V.monotone l)]
    exact hn
  · rintro ⟨Z, hz, _, a, b, eq⟩
    obtain ⟨m, c⟩ := covers V hv hz
    rw [he i m (a.trans c), ← step F f compF a c, eq, step F f compF,
      independent F f V compF (b.trans c) (show V j ⊆ V j from Set.Subset.refl _), idF]
    rfl

theorem compareLimits (hu : exhaust U) (hv : exhaust V)
    (idF : ∀ Z, f Z Z (Set.Subset.refl Z) = LinearMap.id)
    (compF : ∀ A B C (h : A ⊆ B) (l : B ⊆ C),
      (f B C l).comp (f A B h) = f A C (h.trans l)) :
    (∀ i, ∃ j, U i ⊆ V j) ∧ (∀ j, ∃ i, V j ⊆ U i) ∧
    ∃! e : Limit F f U ≃ₗ[k] Limit F f V,
      (∀ i j x y, e (into F f U i x) = into F f V j y ↔ same F f U V i j x y) ∧
      ∀ (u : I → I) (v : J → J)
        (A : ∀ i, F (U i) →ₗ[k] F (U (u i)))
        (B : ∀ j, F (V j) →ₗ[k] F (V (v j))),
        (∀ i j (h : U i ⊆ V j) x,
          same F f U V (u i) (v j) (A i x) (B j (f _ _ h x))) →
        (∀ j i (h : V j ⊆ U i) y,
          same F f U V (u i) (v j) (A i (f _ _ h y)) (B j y)) →
        ∃! p : Module.End k (Limit F f U) × Module.End k (Limit F f V),
          (∀ i x, p.1 (into F f U i x) = into F f U (u i) (A i x)) ∧
          (∀ j y, p.2 (into F f V j y) = into F f V (v j) (B j y)) ∧
          ∀ z, e (p.1 z) = p.2 (e z) := by
  have hUV : ∀ i, ∃ j, U i ⊆ V j := fun i => covers V hv (hu.1 i).2
  have hVU : ∀ j, ∃ i, V j ⊆ U i := fun j => covers U hu (hv.1 j).2
  obtain ⟨g, hg⟩ := crossLift F f U V compF hUV
  obtain ⟨r, hr⟩ := crossLift F f V U compF hVU
  let e : Limit F f U ≃ₗ[k] Limit F f V := LinearEquiv.ofLinearMap g r
    (inverse F f V U compF idF hVU hUV r g hr hg)
    (inverse F f U V compF idF hUV hVU g r hg hr)
  have he : ∀ i j (h : U i ⊆ V j) x, e (into F f U i x) = into F f V j (f _ _ h x) := hg
  have eqv := criterion F f U V compF idF hu hv e he
  refine ⟨hUV, hVU, e, ⟨eqv, ?_⟩, ?_⟩
  · intro u v A B hA hB
    let a := fun i => (into F f U (u i)).comp (A i)
    let b := fun j => (into F f V (v j)).comp (B j)
    have ab (i j) (h : U i ⊆ V j) (x : F (U i)) :
        e (a i x) = b j (f _ _ h x) := (eqv _ _ _ _).mpr (hA i j h x)
    have ba (j i) (h : V j ⊆ U i) (y : F (V j)) :
        e (a i (f _ _ h y)) = b j y := (eqv _ _ _ _).mpr (hB j i h y)
    -- Compare both inputs in one stage of the opposite exhaustion.
    have ha : ∀ i m (l : i ≤ m) x, a m (arrows F f U i m l x) = a i x := by
      intro i m l x
      obtain ⟨j, h⟩ := hUV m
      apply e.injective
      rw [ab m j h, ab i j ((U.monotone l).trans h)]
      exact congrArg (b j) (step F f compF (U.monotone l) h x)
    have hb : ∀ j n (l : j ≤ n) y, b n (arrows F f V j n l y) = b j y := by
      intro j n l y
      obtain ⟨i, h⟩ := hVU n
      rw [← ba n i h, ← ba j i ((V.monotone l).trans h)]
      exact congrArg (fun z => e (a i z)) (step F f compF (V.monotone l) h y)
    let P := Module.DirectLimit.lift k I (fun i => F (U i)) (arrows F f U) a ha
    let Q := Module.DirectLimit.lift k J (fun j => F (V j)) (arrows F f V) b hb
    have hp (i x) : P (into F f U i x) = a i x := Module.DirectLimit.lift_of a ha x
    have hq (j y) : Q (into F f V j y) = b j y := Module.DirectLimit.lift_of b hb y
    refine ⟨(P, Q), ⟨hp, hq, ?_⟩, ?_⟩
    · intro z
      obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
      obtain ⟨j, h⟩ := hUV i
      change e (P (into F f U i x)) = Q (e (into F f U i x))
      rw [hp, he i j h, hq, ab i j h]
    · intro p h
      apply Prod.ext
      · apply Module.DirectLimit.hom_ext
        intro i
        exact LinearMap.ext fun x => (h.1 i x).trans (hp i x).symm
      · apply Module.DirectLimit.hom_ext
        intro j
        exact LinearMap.ext fun y => (h.2.1 j y).trans (hq j y).symm
  · intro e' h
    apply LinearEquiv.ext
    intro z
    obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
    obtain ⟨j, l⟩ := hUV i
    exact ((h.1 i j x _).mpr ((eqv i j x _).mp (he i j l x))).trans (he i j l x).symm

end Liuxiv.TruncationComparison
end
