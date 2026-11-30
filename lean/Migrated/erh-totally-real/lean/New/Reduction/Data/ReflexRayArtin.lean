import New.Reduction.Data.ReflexRayNorm
import Lib.ClassField.Global.ExistenceTheorem
import Lib.ClassField.Global.Chebotarev

/-! # The reflex ray class of an arithmetic Frobenius

The library's Artin symbol of a uniformizer is inverse arithmetic Frobenius.
Use the inverse on the idelic side when assigning ideal classes to arithmetic
Frobenius. Chebotarev then gives degree-one prime representatives outside any
finite bad set (Milne, *Complex Multiplication*, Theorem 9.3). -/

noncomputable section
open NumberField QuotientGroup
open scoped Classical
namespace New
variable (K : Type) [Field K] [NumberField K]

abbrev finiteRayClass (q : ℕ) := (𝔸f K)ˣ ⧸ (principalIdele.range ⊔ finiteRayUnits K q)

private theorem rayOpen (q : ℕ) [NeZero q] :
    (principalIdele.range ⊔ finiteRayUnits K q : Subgroup (𝔸f K)ˣ).IsOpen :=
  Subgroup.isOpen_mono le_sup_right (finiteRayUnits_isOpen K (NeZero.ne q))

/-- Every level away from zero gives a finite discrete idelic quotient. -/
theorem finiteRayClass_finite (q : ℕ) [NeZero q] : Finite (finiteRayClass K q) := by
  have h := finiteIndex_idele_subgroup_of_isOpen _ (rayOpen K q)
    fun x _ ↦ (le_sup_left : principalIdele.range ≤ _) ⟨x,rfl⟩
  exact Subgroup.finite_quotient_of_finiteIndex

theorem finiteRayUnits_antitone {q m : ℕ} (hd : q ∣ m) :
    finiteRayUnits K m ≤ finiteRayUnits K q := by
  obtain ⟨r,rfl⟩ := hd
  intro a ha w
  refine ⟨(ha w).1, (ha w).2.trans ?_⟩
  rw [Nat.cast_mul, map_mul]
  apply mul_le_of_le_one_right'
  simpa only [map_natCast] using
    (show Valued.v (algebraMap K (LocField w) (r : K)) ≤ 1 by
      rw [v_algebraMap_eq_valuation]
      exact_mod_cast w.valuation_le_one (r : 𝓞 K))

/-- Forget the extra ray congruences when passing to a divisor of the level. -/
def rayLevelMap {q m : ℕ} (hd : q ∣ m) : finiteRayClass K m →* finiteRayClass K q :=
  QuotientGroup.map _ _ (MonoidHom.id _) (sup_le_sup_left (finiteRayUnits_antitone K hd) _)

variable [Algebra K Ω]

private theorem exists_arithmeticRayClass (q : ℕ) [NeZero q] :
    ∃ μ : Gal(Ω/K) →* finiteRayClass K q, Continuous μ ∧
      ∀ (a : (𝔸f K)ˣ) (g : Gal(Ω/K)), artinMap Gal(Ω/K) a = g → μ g = mk a⁻¹ := by
  let Q := principalIdele.range ⊔ finiteRayUnits K q
  let _ : DiscreteTopology (finiteRayClass K q) := QuotientGroup.discreteTopology (rayOpen K q)
  let θ := (mk' Q).comp (_root_.invMonoidHom : (𝔸f K)ˣ →* _)
  apply exists_comp_artinMap Gal(Ω/K) θ (QuotientGroup.continuous_mk.comp continuous_inv)
  intro x _
  exact (QuotientGroup.eq_one_iff _).mpr <| Q.inv_mem ((le_sup_left : principalIdele.range ≤ Q) ⟨x,rfl⟩)

/-- Arithmetic Artin map with values in the finite ray class group. -/
def arithmeticRayClass (q : ℕ) [NeZero q] : Gal(Ω/K) →* finiteRayClass K q :=
  (exists_arithmeticRayClass K q).choose

@[fun_prop] theorem continuous_arithmeticRayClass (q : ℕ) [NeZero q] :
    Continuous (arithmeticRayClass K q) := (exists_arithmeticRayClass K q).choose_spec.1

theorem arithmeticRayClass_artin (q : ℕ) [NeZero q] (a : (𝔸f K)ˣ) (g : Gal(Ω/K))
    (h : artinMap Gal(Ω/K) a = g) : arithmeticRayClass K q g = mk a⁻¹ :=
  (exists_arithmeticRayClass K q).choose_spec.2 a g h

theorem rayLevelMap_arithmeticRayClass {q m : ℕ} [NeZero q] [NeZero m] (hd : q ∣ m)
    (g : Gal(Ω/K)) : rayLevelMap K hd (arithmeticRayClass K m g) = arithmeticRayClass K q g := by
  obtain ⟨a,ha⟩ := artinMap_surjective Gal(Ω/K) (g : TopologicalAbelianization _)
  rw [arithmeticRayClass_artin K m a g ha, arithmeticRayClass_artin K q a g ha]
  rfl

omit [Algebra K Ω] in
private theorem localUnit_mem_ray {q : ℕ} {w : FinPlace K} (hq : Valued.v (q : LocField w) = 1)
    (a : (LocField w)ˣ) (ha : Valued.v a.val = 1) : locIdele w a ∈ finiteRayUnits K q := by
  intro v
  by_cases he : v = w
  · subst v
    rw [locIdele_apply_self, hq]
    exact ⟨ha,(Valued.v.map_sub _ _).trans (by simp [ha])⟩
  · simp [locIdele_apply_of_ne he]

/-- At a prime away from the level inertia acts trivially on the ray classes. -/
theorem arithmeticRayClass_inertia {q : ℕ} [NeZero q] {w : FinPlace K} {A : ClosurePlace}
    (hA : IsPlaceOver A w) (hq : Valued.v (q : LocField w) = 1) :
    inertiaGroup Gal(Ω/K) A ≤ (arithmeticRayClass K q).ker := by
  intro g hg
  obtain ⟨u,hu,hs⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hg
  have he : artinMap Gal(Ω/K) (locIdele w u) = (g : TopologicalAbelianization _) :=
    (artinMap_locIdele _ _).trans (hA.artinAt_eq_of_localArtin_eq hs)
  rw [MonoidHom.mem_ker, arithmeticRayClass_artin K q _ g he]
  exact (QuotientGroup.eq_one_iff _).mpr ((principalIdele.range ⊔ finiteRayUnits K q).inv_mem
    ((le_sup_right : finiteRayUnits K q ≤ _) (localUnit_mem_ray K hq u hu)))

/-- Any arithmetic Frobenius at a prime away from the level maps to its
positive prime class, independent of both the lift and the local uniformizer. -/
theorem arithmeticRayClass_frobenius {q : ℕ} [NeZero q] {w : FinPlace K} {A : ClosurePlace}
    (hA : IsPlaceOver A w) (hq : Valued.v (q : LocField w) = 1)
    {g : Gal(Ω/K)} (hg : IsFrob A w.q g) :
    arithmeticRayClass K q g = mk (locIdele w (uniformizer w)) := by
  obtain ⟨s,hs,hπ⟩ := hA.exists_isFrob_localArtin_eq_inv (Γ := Gal(Ω/K)) (v_uniformizer w)
  have he : artinMap Gal(Ω/K) (locIdele w (uniformizer w)) = ((s.val⁻¹ : Gal(Ω/K)) : TopologicalAbelianization _) :=
    (artinMap_locIdele _ _).trans (hA.artinAt_eq_of_localArtin_eq hπ)
  have hx := arithmeticRayClass_artin K q _ _ he
  have hsg := arithmeticRayClass_inertia K hA hq (hs.inv_mul_mem_inertiaGroup hg)
  have heq : arithmeticRayClass K q g = arithmeticRayClass K q s.val := by
    apply Eq.symm
    simpa only [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] using hsg
  rw [heq]
  simpa only [map_inv, QuotientGroup.mk_inv, inv_inj] using hx

/-- Every ray class has a degree-one prime representative avoiding the specified
finite bad set. All Frobenii at the selected prolongation give the same class. -/
theorem exists_prime_ray_representative (q : ℕ) [NeZero q] (a : (𝔸f K)ˣ)
    {S : Set (FinPlace K)} (hS : S.Finite) :
    ∃ (w : FinPlace K), w ∉ S ∧ w.q.Prime ∧
      (mk (locIdele w (uniformizer w)) : finiteRayClass K q) = mk a ∧
      ∃ A : ClosurePlace, IsPlaceOver A w ∧
        ∀ g : Gal(Ω/K), IsFrob A w.q g → arithmeticRayClass K q g = mk a := by
  let _ : DiscreteTopology (finiteRayClass K q) := QuotientGroup.discreteTopology (rayOpen K q)
  let W := (arithmeticRayClass K q) ⁻¹' ({mk a} : Set (finiteRayClass K q))
  have hW : IsOpen W := (isOpen_discrete _).preimage (continuous_arithmeticRayClass K q)
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (artinMap Gal(Ω/K) a⁻¹)
  have hg' : g ∈ W := by
    change arithmeticRayClass K q g = mk a
    simpa using arithmeticRayClass_artin K q a⁻¹ g hg.symm
  obtain ⟨w,hw,hp,A,hA,_,_,_,hall⟩ := chebotarev hW ⟨g,hg'⟩ hS
  obtain ⟨s,hs,hsym⟩ := hA.exists_isFrob_localArtin_eq_inv (Γ := Gal(Ω/K)) (v_uniformizer w)
  have he : artinMap Gal(Ω/K) (locIdele w (uniformizer w)) = ((s.val⁻¹ : Gal(Ω/K)) : TopologicalAbelianization _) :=
    (artinMap_locIdele _ _).trans (hA.artinAt_eq_of_localArtin_eq hsym)
  have hval := arithmeticRayClass_artin K q _ _ he
  have hx : arithmeticRayClass K q s.val = mk a := hall s.val hs
  refine ⟨w,hw,hp,?_,A,hA,hall⟩
  simpa only [map_inv, hx, QuotientGroup.mk_inv, inv_inj] using hval.symm

namespace CMType
variable (E : Type) [Field E] [CMType E] (baseEmb : E →ₐ[ℚ] galoisClosureC E)
variable [Algebra (reflexField E) Ω]

/-- The compatible finite-level arithmetic class attached to the actual marked type. -/
def reflexArithmeticClass (q : ℕ) [NeZero q] :=
  (reflexRayClassNorm E baseEmb q).comp (arithmeticRayClass (reflexField E) q)

theorem reflexArithmeticClass_artin (q : ℕ) [NeZero q] (a : (𝔸f (reflexField E))ˣ) (g : Gal(Ω/(reflexField E)))
    (h : artinMap Gal(Ω/(reflexField E)) a = g) :
    reflexArithmeticClass E baseEmb q g = QuotientGroup.mk ((a.map (reflexFiniteNorm E baseEmb))⁻¹) := by
  rw [reflexArithmeticClass, MonoidHom.comp_apply, arithmeticRayClass_artin _ q _ _ h, reflexRayClassNorm_mk, map_inv]

theorem reflexArithmeticClass_frobenius {q : ℕ} [NeZero q] {w : FinPlace (reflexField E)} {A : ClosurePlace}
    (hA : IsPlaceOver A w) (hq : Valued.v (q : LocField w) = 1)
    {g : Gal(Ω/(reflexField E))} (hg : IsFrob A w.q g) :
    reflexArithmeticClass E baseEmb q g = QuotientGroup.mk
      ((locIdele w (uniformizer w)).map (reflexFiniteNorm E baseEmb)) := by
  rw [reflexArithmeticClass, MonoidHom.comp_apply, arithmeticRayClass_frobenius _ hA hq hg, reflexRayClassNorm_mk]

theorem rayLevelMap_reflexArithmeticClass {q m : ℕ} [NeZero q] [NeZero m] (hd : q ∣ m)
    (g : Gal(Ω/(reflexField E))) :
    rayLevelMap E hd (reflexArithmeticClass E baseEmb m g) = reflexArithmeticClass E baseEmb q g := by
  obtain ⟨a,ha⟩ := artinMap_surjective Gal(Ω/(reflexField E)) (g : TopologicalAbelianization _)
  rw [reflexArithmeticClass_artin E baseEmb m a g ha, reflexArithmeticClass_artin E baseEmb q a g ha]
  rfl

end CMType
end New
