module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace subsemiringDep
variable {p : ℕ} [Fact p.Prime]

def matrixGtEval {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem wittVectorIdentity_107 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (matrixGtEval x a) = matrixGtEval (f x) (WittVector.map f a) := by
  ext j; simp [matrixGtEval, WittVector.map_coeff]

theorem wittVectorIdentity_129 {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = matrixGtEval x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, matrixGtEval, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (x ^ p ^ i) ^ p ^ (n - i) = x ^ p ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring

theorem wittVectorIdentity_90 {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = matrixGtEval x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, wittVectorIdentity_107, wittVectorIdentity_129]

theorem wittVectorIdentity_97 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = matrixGtEval x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx : f (X none) = x := by simp [f]
  have ha : WittVector.map f (WittVector.mk p fun i => (X (some i) : MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (wittVectorIdentity_90 (p := p) (X none : MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, wittVectorIdentity_107, hx, ha] at this

end subsemiringDep

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : MulCompatibleAddSubgroups S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem wittVectorEqCoeff (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [subsemiringDep.wittVectorIdentity_97]; simp [subsemiringDep.matrixGtEval]

namespace subsemiringDep
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def fMemIdeal (Φ : MulCompatibleAddSubgroups S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

theorem addMonoidAlgebraIff {Φ : MulCompatibleAddSubgroups S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ fMemIdeal Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _

def subringWittVector_2 (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem coeffIff_24 {A : Subring S} {w : WittVector p S} : w ∈ subringWittVector_2 A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]

def mapDomainEqDegree (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem coeffIff_25 {Φ : MulCompatibleAddSubgroups S} {γ : ℤ} {c : WittVector p S} :
    mapDomainEqDegree γ c ∈ subringWittVector_2 (fMemIdeal Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [coeffIff_24]
  refine forall_congr' fun j => ?_
  rw [mapDomainEqDegree, wittVectorEqCoeff, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, addMonoidAlgebraIff]
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [e]

theorem addIdentity_15 (γ : ℤ) (c d : WittVector p S) : mapDomainEqDegree γ (c + d) = mapDomainEqDegree γ c + mapDomainEqDegree γ d := by
  simp [mapDomainEqDegree, mul_add]

theorem mapNegMulNegEq (γ : ℤ) (c : WittVector p S) : mapDomainEqDegree γ (-c) = -mapDomainEqDegree γ c := by
  rw [mapDomainEqDegree, mapDomainEqDegree, map_neg, mul_neg]

theorem addEqMul_8 (γ δ : ℤ) (c d : WittVector p S) : mapDomainEqDegree (γ + δ) (c * d) = mapDomainEqDegree γ c * mapDomainEqDegree δ d := by
  simp only [mapDomainEqDegree, map_mul, LaurentPolynomial.T_add]; ring

def algebraicIndependentEqZero (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem coeffIdentity_130 {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (algebraicIndependentEqZero m a).coeff j = a.coeff j := by
  simp [algebraicIndependentEqZero, h]

theorem existsSupport {Φ : MulCompatibleAddSubgroups S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : AnalyticAtCondition Φ γ m a) :
    mapDomainEqDegree γ (algebraicIndependentEqZero m a) ∈ subringWittVector_2 (fMemIdeal Φ) := by
  rw [coeffIff_25]; intro j
  simp only [algebraicIndependentEqZero, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _

theorem coeffIff_19 {Φ : MulCompatibleAddSubgroups S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : mapDomainEqDegree γ c ∈ subringWittVector_2 (fMemIdeal Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : AnalyticAtCondition Φ γ m a := fun j hj => by
  rw [e j hj]; exact coeffIff_25.1 h j

end subsemiringDep

open subsemiringDep

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : MulCompatibleAddSubgroups S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem wittVectorIffCoeff : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)

namespace subsemiringDep
theorem powerSeriesIdentity_4 {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := wittVectorIffCoeff.2 h
theorem wittVectorIdentity_26 (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (algebraicIndependentEqZero m a) = WittVector.truncate (m + 1) a :=
  powerSeriesIdentity_4 fun j hj => coeffIdentity_130 a hj
end subsemiringDep

set_option linter.unusedSectionVars false
theorem AnalyticAtCondition.aevalIff : AnalyticAtCondition Φ γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem AnalyticAtCondition.ackMembership : AnalyticAtCondition Φ 0 m (1 : WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _

theorem AnalyticAtCondition.of_eqImpl (ha : AnalyticAtCondition Φ γ m a) (e : γ = δ) : AnalyticAtCondition Φ δ m a := e ▸ ha

theorem AnalyticAtCondition.add (ha : AnalyticAtCondition Φ γ m a) (hb : AnalyticAtCondition Φ γ m b) : AnalyticAtCondition Φ γ m (a + b) := by
  refine coeffIff_19 (c := algebraicIndependentEqZero m a + algebraicIndependentEqZero m b) ?_ ?_
  · rw [addIdentity_15]; exact add_mem (existsSupport ha) (existsSupport hb)
  · refine wittVectorIffCoeff.1 ?_
    rw [map_add, map_add, wittVectorIdentity_26, wittVectorIdentity_26]

theorem AnalyticAtCondition.existsCharZeroIsAlgClosed (ha : AnalyticAtCondition Φ γ m a) : AnalyticAtCondition Φ γ m (-a) := by
  refine coeffIff_19 (c := -algebraicIndependentEqZero m a) ?_ ?_
  · rw [mapNegMulNegEq]; exact neg_mem (existsSupport ha)
  · refine wittVectorIffCoeff.1 ?_
    rw [map_neg, map_neg, wittVectorIdentity_26]

theorem AnalyticAtCondition.mul (ha : AnalyticAtCondition Φ γ m a) (hb : AnalyticAtCondition Φ δ m b) : AnalyticAtCondition Φ (γ + δ) m (a * b) := by
  refine coeffIff_19 (c := algebraicIndependentEqZero m a * algebraicIndependentEqZero m b) ?_ ?_
  · rw [addEqMul_8]; exact mul_mem (existsSupport ha) (existsSupport hb)
  · refine wittVectorIffCoeff.1 ?_
    rw [map_mul, map_mul, wittVectorIdentity_26, wittVectorIdentity_26]

theorem AnalyticAtCondition.pow (ha : AnalyticAtCondition Φ γ m a) (r : ℕ) : AnalyticAtCondition Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact AnalyticAtCondition.ackMembership.of_eqImpl (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).of_eqImpl (by push_cast; ring)

theorem AnalyticAtCondition.mprInProof {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, AnalyticAtCondition Φ γ m (c i)) :
    AnalyticAtCondition Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact AnalyticAtCondition.aevalIff
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem AnalyticAtCondition.lamWittVector {x : S} (hx : x ∈ Φ.F γ) : AnalyticAtCondition Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _

theorem AnalyticAtCondition.mono (hm : Monotone Φ.F) (ha : AnalyticAtCondition Φ γ m a) (h : γ ≤ δ) : AnalyticAtCondition Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)

theorem AnalyticAtCondition.coeffEqSupport {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : AnalyticAtCondition Φ 0 m (coeffEqSupport p k S c) := fun j _ => by
  rw [WittVectorDegrees.coeffEqSupport, WittVector.map_coeff, zero_mul]; exact hk _

theorem AnalyticAtCondition.arithmeticActionImpl {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, AnalyticAtCondition Φ γ m (z i)) (i : Fin n) :
    AnalyticAtCondition Φ γ m (arithmeticActionImpl B z i) := by
  simp only [WittVectorDegrees.arithmeticActionImpl, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact AnalyticAtCondition.mprInProof fun l _ => ((AnalyticAtCondition.coeffEqSupport hk (B i l)).mul (hz l)).of_eqImpl (zero_add γ)

namespace subsemiringDep
theorem coeffIdentity_17 {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨u, rfl⟩ : ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u + v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]
end subsemiringDep

theorem coeffMemA (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have selImpl : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have hCNotMemAdjoin : ∀ l, c.coeff l ∈ A := by
    have : c ∈ subringWittVector_2 A := by
      refine add_mem (coeffIff_24.2 fun l => ?_) (coeffIff_24.2 fun l => ?_) <;>
      · rw [selImpl]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact coeffIff_24.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2Impl := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [selImpl]; simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + b2Impl)) := by
    have singleIdentity : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have evalIdentity : WittVector.select P b + b2Impl = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -singleIdentity - evalIdentity
  have hab := subsemiringDep.coeffIdentity_17 (hi a) (hi b)
  have hcab := subsemiringDep.coeffIdentity_17 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [selImpl, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [selImpl]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [selImpl]; simp [P]
    have h3 : b2Impl.coeff j = b.coeff j := by rw [selImpl]; simp [P]
    rw [h1, h2, h3]
    convert hCNotMemAdjoin j using 1; ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [selImpl, if_neg hl]

end WittVectorDegrees
