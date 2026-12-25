import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.MvPolynomialPolynomial2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.SubmodulePolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.SubmoduleMvPolynomial

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem memUnionMvPolynomial {p q : MvPolynomial φ S} {y : ℕ} (hp : ExpCardCondition u p y) (hq : ExpCardCondition u q y) :
    ExpCardCondition u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem memAddMvPolynomial {p q : MvPolynomial φ S} {y y' : ℕ} (hp : ExpCardCondition u p y) (hq : ExpCardCondition u q y') :
    ExpCardCondition u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem arithmeticInProof_204 {p : MvPolynomial φ S} {y y' : ℕ} (hp : ExpCardCondition u p y) (h : y ≤ y') :
    ExpCardCondition u p y' :=
  fun b hb => (hp b hb).trans h

private theorem mvPolynomialInProof_384 (c : S) : ExpCardCondition u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem mvPolynomialSucc {p : MvPolynomial φ S} {y : ℕ} (hp : ExpCardCondition u p y) (n : ℕ) :
    ExpCardCondition u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using mvPolynomialInProof_384 u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using memAddMvPolynomial u ih hp

private theorem mvPolynomialInProof_389 (v : φ) : ExpCardCondition u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem sumApplySmulApply {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, ExpCardCondition u (p i) y) : ExpCardCondition u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionMvPolynomial u (hp i (Finset.mem_insert_self _ _)) (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem hwHq (v : φ) (hvImpl : 0 < u v) {q : MvPolynomial φ S}
    (hq : ExpCardCondition u (q - X v) (u v - 1)) (a : ℕ) : ExpCardCondition u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine sumApplySmulApply u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := memAddMvPolynomial u (memAddMvPolynomial u (mvPolynomialSucc u hq (m + 1)) (mvPolynomialSucc u (mvPolynomialInProof_389 u v) (m + 1 + k - (m + 1))))
    (by simpa using mvPolynomialInProof_384 u ((m + 1 + k).choose (m + 1) : S))
  refine arithmeticInProof_204 u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem powBoundInProof_291 (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have hExpIdentity_3 : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have e3Impl : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (hExpIdentity_3 ht)))
    have e4 : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right e3Impl))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right e4))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def mvPolynomialPolynomial_17 (mvPolynomialInProof_1027 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp mvPolynomialInProof_1027

private def polynomialMvPolynomial_40 (mvPolynomialInProof_1027 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (mvPolynomialPolynomial_17 mvPolynomialInProof_1027) (C Polynomial.X) fun _ => Commute.all _ _

private def mvPolynomialPolynomial_15 (mvPolynomialInProof_1027 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((mvPolynomialPolynomial_17 mvPolynomialInProof_1027).restrictScalars K).toLinearMap

private def submoduleMvPolynomial_15 (mvPolynomialInProof_1027 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (mvPolynomialPolynomial_15 mvPolynomialInProof_1027) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (mvPolynomialInProof_1027 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem mvPolynomialIdentity_239 (q : MvPolynomial φ L) : mvPolynomialPolynomial_17 mvPolynomialInProof_1027 q = MvPolynomial.map Polynomial.C (mvPolynomialInProof_1027 q) := rfl

private theorem polynomialIdentity_78 (q : MvPolynomial φ L) : polynomialMvPolynomial_40 mvPolynomialInProof_1027 (Polynomial.C q) = mvPolynomialPolynomial_17 mvPolynomialInProof_1027 q := by
  simp [polynomialMvPolynomial_40]

private theorem polynomialIdentity_56 (q : MvPolynomial φ L) :
    polynomialMvPolynomial_40 mvPolynomialInProof_1027 (Polynomial.monomial 1 q) = C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 q := by
  simp [polynomialMvPolynomial_40, mul_comm]

private theorem polynomialMembership_9 {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 q ∈ submoduleMvPolynomial_15 mvPolynomialInProof_1027 U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem submoduleSpanSpanOfTower {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U).FG := by
  obtain ⟨S, hS⟩ := hU.map (mvPolynomialPolynomial_15 mvPolynomialInProof_1027)
  refine ⟨S, ?_⟩
  rw [submoduleMvPolynomial_15, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem polynomialMembership_3 {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, ExpCardCondition w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 q ∈ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (mBoundSubmoduleBoundLe _ _ _ (Nat.le_add_right _ _) hy)
          (mBoundSubmoduleBoundLe _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (mvPolynomialInProof_1027 c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 (c • q) = mvPolynomialPolynomial_17 mvPolynomialInProof_1027 c * (C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact mulLeAdd_15 _ _ _ _ _ (Submodule.mul_mem_mul (mvPolynomialMembership_18 _ _ _ hy') hy) }
  have hLe_75 : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, zBound_3 _ _ _ (polynomialMembership_9 mvPolynomialInProof_1027 hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := hLe_75 (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (mvPolynomialInProof_1027 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem polynomialEqMvPolynomial_5 (v : φ) : polynomialMvPolynomial_40 mvPolynomialInProof_1027 (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (mvPolynomialInProof_1027 (X v) ^ a v - X v ^ a v) := by
  rw [polynomialIdentity_78, mvPolynomialIdentity_239]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem submodulePolynomialLeRestrict (prodMulDistribHprod : ∀ v, a v * w v = g) (hlead : ∀ v, ExpCardCondition w (mvPolynomialInProof_1027 (X v) - X v) (w v - 1)) :
    submodulePolynomial U a ≤ ((submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) g).restrictScalars K).comap ((polynomialMvPolynomial_40 mvPolynomialInProof_1027).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [polynomialIdentity_78, mvPolynomialIdentity_239, map_pow]
    refine mvPolynomialMembership_18 _ _ _ ?_
    have hw : ExpCardCondition w (mvPolynomialInProof_1027 (X v)) (w v) := by
      have := memUnionMvPolynomial w (arithmeticInProof_204 _ (hlead v) (Nat.sub_le _ _)) (mvPolynomialInProof_389 w v)
      simpa using this
    have := mvPolynomialSucc w hw (a v)
    rwa [prodMulDistribHprod v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [polynomialIdentity_56]
    exact zBound_3 _ _ _ (polynomialMembership_9 mvPolynomialInProof_1027 hx)

private theorem submoduleLeRestrictScalars (prodMulDistribHprod : ∀ v, a v * w v = g) (hlead : ∀ v, ExpCardCondition w (mvPolynomialInProof_1027 (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) (n * g)).restrictScalars L).comap (polynomialMvPolynomial_40 mvPolynomialInProof_1027).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_one, zero_mul]
    simpa using mvPolynomialMembership_18 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) (mvPolynomialInProof_384 w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : polynomialMvPolynomial_40 mvPolynomialInProof_1027 y ∈ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) g :=
      (Submodule.span_le (p := ((submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) g).restrictScalars L).comap (polynomialMvPolynomial_40 mvPolynomialInProof_1027).toLinearMap)).2
        (fun z hz => by
          have := submodulePolynomialLeRestrict mvPolynomialInProof_1027 w g a prodMulDistribHprod hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_mul]
    rw [add_mul, one_mul]
    exact mulLeAdd_15 _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (mvPolynomialInProof_1027 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem posOfNeZeroMulZero (hg : 0 < g) (prodMulDistribHprod : ∀ v, a v * w v = g)
    (hlead : ∀ v, ExpCardCondition w (mvPolynomialInProof_1027 (X v) - X v) (w v - 1)) (v : φ) :
    ExpCardCondition w (mvPolynomialInProof_1027 (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by have := prodMulDistribHprod v; rw [h, mul_zero] at this; omega
  have := hwHq w v hw (hlead v) (a v)
  rwa [prodMulDistribHprod v] at this

private theorem submoduleLeRestrictScalars_2 (hg : 0 < g) (prodMulDistribHprod : ∀ v, a v * w v = g)
    (hlead : ∀ v, ExpCardCondition w (mvPolynomialInProof_1027 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 f₀ ∈ I)
    (polynomialInProof_118 : ∀ v, X v ^ a v + C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 (h v) ∈ I) :
    Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) ((s + 1) * g - 1)).restrictScalars L).comap
        (polynomialMvPolynomial_40 mvPolynomialInProof_1027).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) (g - 1)).restrictScalars L).comap (polynomialMvPolynomial_40 mvPolynomialInProof_1027).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [polynomialIdentity_56]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [map_add, polynomialEqMvPolynomial_5, polynomialIdentity_56]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (mvPolynomialInProof_1027 (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 (h v) = (X v ^ a v + C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 (h v)) +
          MvPolynomial.map Polynomial.C (mvPolynomialInProof_1027 (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (polynomialInProof_118 v)
        (mvPolynomialMembership_18 _ _ _ (posOfNeZeroMulZero mvPolynomialInProof_1027 w g a hg prodMulDistribHprod hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := submoduleLeRestrictScalars mvPolynomialInProof_1027 w g a prodMulDistribHprod hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, hie⟩ := Submodule.mem_sup.1 hx'
    rw [← hie, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine mBoundSubmoduleBoundLe _ _ _ ?_ (mulLeAdd_15 _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := submoduleLeRestrictScalars mvPolynomialInProof_1027 w g a prodMulDistribHprod hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (mBoundSubmoduleBoundLe _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem submoduleLeRestrictScalars_3 (hg : 0 < g) (prodMulDistribHprod : ∀ v, a v * w v = g)
    (hlead : ∀ v, ExpCardCondition w (mvPolynomialInProof_1027 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 f₀ ∈ I)
    (polynomialInProof_118 : ∀ v, X v ^ a v + C Polynomial.X * mvPolynomialPolynomial_17 mvPolynomialInProof_1027 (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) := Submodule.span _
    ((Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L)))).map (polynomialMvPolynomial_40 mvPolynomialInProof_1027).toLinearMap : Set _)
  have hIsDedekindDomainIff : ∀ y ∈ Submodule.span L (submodulePolynomial U a : Set (Polynomial (MvPolynomial φ L))), polynomialMvPolynomial_40 mvPolynomialInProof_1027 y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have hMaxIdentity : ∀ n, T ^ n ≤ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact submoduleLeRestrictScalars mvPolynomialInProof_1027 w g a prodMulDistribHprod hlead n hy
  have coefficientNormInProof : Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ submoduleMvPolynomial_15 mvPolynomialInProof_1027 U ≤
      T ⊔ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) = polynomialMvPolynomial_40 mvPolynomialInProof_1027 (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (mvPolynomialInProof_1027 (X v) ^ a v - X v ^ a v) := by
        rw [polynomialEqMvPolynomial_5]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (hIsDedekindDomainIff _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (mvPolynomialMembership_18 _ _ _ (posOfNeZeroMulZero mvPolynomialInProof_1027 w g a hg prodMulDistribHprod hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : mvPolynomialPolynomial_15 (K := K) mvPolynomialInProof_1027 q = polynomialMvPolynomial_40 mvPolynomialInProof_1027 (Polynomial.monomial 1 q) := by
        rw [polynomialIdentity_56]; rfl
      rw [e]
      exact hIsDedekindDomainIff _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have coefficientNormMvPolynomial : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact submoduleLeRestrictScalars_2 mvPolynomialInProof_1027 w g a hg prodMulDistribHprod hlead f₀ h s hs I hI0 polynomialInProof_118 hy
  calc _ ≤ (T ⊔ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) (g - 1)) ^ (s + 1) := pow_le_pow_left' coefficientNormInProof _
    _ ≤ T ^ (s + 1) ⊔ submoduleMvPolynomial_9 w g (submoduleMvPolynomial_15 mvPolynomialInProof_1027 U) ((s + 1) * g - 1) :=
      powBoundInProof_291 T _ g hg (mulLeAdd_15 _ _ _) (mBoundSubmoduleBoundLe _ _ _) hMaxIdentity s
    _ ≤ _ := sup_le coefficientNormMvPolynomial le_sup_right

end Power

theorem hnormHcomapEq : ArithmeticCondition_50 := by
  intro hDepPos_3 hnorm σ φ K _ _ _ _ w f τ U a γ g hcomapEq
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) hcomapEq.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := hcomapEq.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := mvPolynomialLeSubmodule (K := K) (L := FractionRingSubalgebraOpensCarrier f K) hDepPos_3 hnorm
    (U.map (mvPolynomialInProof_215 f).toLinearMap) (hcomapEq.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh hHLeExp using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs hHLeExp
  have hlift : ∀ Q, mvPolynomialPolynomial_9 f (mvPolynomialPolynomial_4 τ Q) = C Polynomial.X * mvPolynomialPolynomial_17 (mvPolynomialInProof_316 f τ) (mvPolynomialInProof_215 f Q) := by
    intro Q
    rw [mvPolynomialIdentity_239, mvPolynomialIdentity_90 f τ hcomapEq.shift.base]
    simp only [mvPolynomialPolynomial_9, mvPolynomialPolynomial_4, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (mvPolynomialInProof_215 f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (mvPolynomialInProof_215 f (K := K)).toRingHom from RingHom.ext fun x => Polynomial.map_C _]
  have hlead : ∀ v, ExpCardCondition (w ∘ f) (mvPolynomialInProof_316 f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : mvPolynomialInProof_316 f τ (X v) - X v = MvPolynomial.map (mvPolynomialInProof_215 f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [mvPolynomialInProof_316, map_sub]
    rw [h1] at hβ
    have := hcomapEq.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have hspanImpl : Ideal.span ((U.map (mvPolynomialInProof_215 f).toLinearMap : Submodule K (MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K))) :
      Set (MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K))) = ⊤ := by
    obtain ⟨R, hR, hR0Impl, hRs⟩ := hcomapEq.relBound_6
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnitMvPolynomial f hR0Impl hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (mvPolynomialPolynomial_4 τ f₀) (Set.range fun v => X v ^ a v + mvPolynomialPolynomial_4 τ (h v))
  have hI0 : C Polynomial.X * mvPolynomialPolynomial_17 (mvPolynomialInProof_316 f τ) (mvPolynomialInProof_215 f f₀) ∈ Ideal.span (mvPolynomialPolynomial_9 f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have polynomialInProof_118 : ∀ v, X v ^ a v + C Polynomial.X * mvPolynomialPolynomial_17 (mvPolynomialInProof_316 f τ) (h₁ v) ∈ Ideal.span (mvPolynomialPolynomial_9 f '' G) := by
    intro v
    rw [← hHLeExp v, ← hlift]
    have e : mvPolynomialPolynomial_9 f (X v ^ a v + mvPolynomialPolynomial_4 τ (h v)) = X v ^ a v + mvPolynomialPolynomial_9 f (mvPolynomialPolynomial_4 τ (h v)) := by
      simp [mvPolynomialPolynomial_9]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := monicMemI (w ∘ f) g _ a s _ hg hcomapEq.box
    (submoduleSpanSpanOfTower (mvPolynomialInProof_316 f τ) (hcomapEq.fg.map _))
    (submoduleLeRestrictScalars_3 (mvPolynomialInProof_316 f τ) (w ∘ f) g a hg hcomapEq.box hlead _ h₁ s hs _ hI0 polynomialInProof_118)
    (polynomialMembership_3 (mvPolynomialInProof_316 f τ) (w ∘ f) g hspanImpl)
  obtain ⟨M, hM0Impl, hMs, hMI⟩ := leadingCoeffDistinct f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, hM0Impl, hMs, hMI⟩

end Arithmetic.WittCoordinateVanishing
