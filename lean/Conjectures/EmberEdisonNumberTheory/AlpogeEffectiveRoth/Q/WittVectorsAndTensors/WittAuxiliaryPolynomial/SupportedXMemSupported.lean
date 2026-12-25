module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.PderivCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.RangeEqZero

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace SumAntidiagonalSuccHbdTheory

theorem wittVectorIdentity_103 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem wittVectorEqX {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem shiftEqP (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := subfieldIdentity φ (fun i' => WittVector.map Polynomial.C (aevalIdentity p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (aevalIdentity p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = aevalIdentity p k := by
    funext i'
    rw [map_add, wittVectorIdentity_103, wittVectorEqX]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, depEqQ] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end SumAntidiagonalSuccHbdTheory

theorem constantCoeffIdentity_3 (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := subfieldIdentity ψ (fun i => coeffEqSupport p k _ (z i) + aevalIdentity p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (coeffEqSupport p k _ (z i) + aevalIdentity p k i)) = z := by
    funext i
    rw [map_add, wittVectorIdentity_40]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (aevalIdentity p k i) = 0 := by
      ext j; simp [aevalIdentity, ψ]
    rw [this, add_zero]
    exact SumAntidiagonalSuccHbdTheory.wittVectorEqX _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem shiftGt_4 (z : Fin n → WittVector p k) : TopComapBoundConstData (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, subfieldIdentity]
    conv_rhs => rw [trans, subfieldIdentity]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (aevalIdentity p k i')) =
        WittVector.map Polynomial.C (coeffEqSupport p k _ (z i') + aevalIdentity p k i') := by
      rw [SumAntidiagonalSuccHbdTheory.wittVectorIdentity_103, ← wittVectorEqAevalIdentity_2 (k := k) (fun i => coeffEqSupport p k _ (z i) + aevalIdentity p k i) i',
        SumAntidiagonalSuccHbdTheory.wittVectorIdentity_103]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (aevalIdentity p k i') =
        WittVector.map Polynomial.C (aevalIdentity p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, wittVectorEqAevalIdentity_2]
    have h3 : WittVector.map Polynomial.C (coeffEqSupport p k (MvPolynomial (V n) k) (z i')) =
        coeffEqSupport p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [coeffEqSupport, coeffEqSupport, SumAntidiagonalSuccHbdTheory.wittVectorIdentity_103]; congr 1
    rw [map_add, map_add, h1, wittVectorIdentity_40, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem supportedToSubring (z : Fin n → WittVector p k) : ConstVarSaturationData wittVector_52 (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | wittVector_52 u < wittVector_52 ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, wittVector_52 ((i, l) : V n) < wittVector_52 ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [wittVector_52]; nlinarith
  have hc : ∀ l, (coeffEqSupport p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [coeffEqSupport, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (aevalIdentity p k i).coeff l ∈ A := fun l hl => by
    simp only [aevalIdentity, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have hcar := coeffMemA A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (coeffEqSupport p k _ (z i) + aevalIdentity p k i).coeff j := by
    simp [trans, depEqCoeff]
  rw [e]
  have hX : (aevalIdentity p k i).coeff j = X (i, j) := by simp [aevalIdentity]
  have e2 : (coeffEqSupport p k _ (z i) + aevalIdentity p k i).coeff j - X (i, j) =
      ((coeffEqSupport p k _ (z i) + aevalIdentity p k i).coeff j - (coeffEqSupport p k _ (z i)).coeff j - (aevalIdentity p k i).coeff j) +
        (coeffEqSupport p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem hcar (hc j)

namespace SumAntidiagonalSuccHbdTheory

theorem shiftEqWittVector (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (aevalIdentity p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, depEqCoeff]

theorem wittVectorEqPolynomial (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (aevalIdentity p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [aevalIdentity]

theorem wittVectorMemSupported (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem valueEqZero_7 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | wittVector_52 u ≤ wittVector_52 v} := by
  obtain ⟨i', j⟩ := v
  rw [shiftEqWittVector]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | wittVector_52 u < wittVector_52 ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have hBotIdentity : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have hCoeffEqBy_16 : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, wittVector_52 ((i', l) : V n) < wittVector_52 ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [wittVector_52]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (aevalIdentity p k i')).coeff l ∈ B := by
      intro l hl; apply hBotIdentity; intro a
      rw [wittVectorEqPolynomial, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => hBotIdentity _ fun a => wittVectorMemSupported s l a
    have hcar := hCoeffEqBy_16 _ (coeffMemA B j ha hb) a
    have hmono : supported k s ≤ supported k {u | wittVector_52 u ≤ wittVector_52 ((i', j) : V n)} :=
      supported_mono fun u (hu : wittVector_52 u < _) => show wittVector_52 u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (aevalIdentity p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using hcar)) ?_)
      (wittVectorMemSupported _ j a)
    rw [wittVectorEqPolynomial, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show wittVector_52 _ ≤ wittVector_52 _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, wittVectorEqPolynomial, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show wittVector_52 _ ≤ wittVector_52 _ from le_rfl), Subalgebra.zero_mem _]

end SumAntidiagonalSuccHbdTheory

namespace SumAntidiagonalSuccHbdTheory

def mvPolynomialInProof_451 (σ : Type*) (w : σ → ℕ) : MulCompatibleAddSubgroups (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, hbdImpl, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using hbdImpl
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem mvPolynomialIffCoeff_2 {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (mvPolynomialInProof_451 σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl

theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (depInProof_15 p) c + a = depInProof_15 p v := by
  let Φ := mvPolynomialInProof_451 (k := k) (V n) (depInProof_15 p)
  have hx : AnalyticAtCondition Φ 1 v.2 (WittVector.map Polynomial.C (aevalIdentity p k v.1)) := by
    intro j _
    rw [wittVectorEqPolynomial, mvPolynomialIffCoeff_2]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [WeightedHomogeneousComponentEqZeroTheory.aEqFinsupp hc, WeightedHomogeneousComponentEqZeroTheory.finsuppIdentity_10]; simp [depInProof_15]
    · simp at hc
  have hy : AnalyticAtCondition Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply AnalyticAtCondition.lamWittVector
      rw [mvPolynomialIffCoeff_2]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 hc]; simp
      · simp at hc
    · exact AnalyticAtCondition.aevalIff
  have := (hx.add hy) v.2 le_rfl
  rw [← shiftEqWittVector, mvPolynomialIffCoeff_2] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

def aevalEqPolynomial (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shiftEqP, smul_eq_mul]
    ring

theorem shiftCoeff (i : Fin n) (P : MvPolynomial (V n) k) :
    aevalEqPolynomial (p := p) i P = (shift p k i P).coeff 1 := rfl

end SumAntidiagonalSuccHbdTheory

theorem depInProof_37 [CharP k p] [PerfectRing k p] :
    LocSubmoduleCondition_2 (depInProof_15 p) (wittVector_52 (n := n)) (fun i => shift p k i) where
  hValuePos_10 v := pow_pos (Fact.out : p.Prime).pos _
  iEqJ := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := SumAntidiagonalSuccHbdTheory.shiftEqP i P
  hom i v a := SumAntidiagonalSuccHbdTheory.hom i v a
  supp i v a := SumAntidiagonalSuccHbdTheory.valueEqZero_7 i v a
  ker F hF := by
    by_contra hallImpl
    push Not at hallImpl
    apply notIrreducible (p := p) _ hF
    rintro ⟨i, j⟩
    refine pderivEqZero_7 i (SumAntidiagonalSuccHbdTheory.aevalEqPolynomial (p := p) i) ?_ ?_ ?_ (hallImpl i) j
    · intro v hvImpl
      rw [SumAntidiagonalSuccHbdTheory.shiftCoeff, SumAntidiagonalSuccHbdTheory.shiftEqWittVector]
      simp [hvImpl]
    · rw [SumAntidiagonalSuccHbdTheory.shiftCoeff, SumAntidiagonalSuccHbdTheory.shiftEqWittVector]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := rangeEqZero_2 (aevalIdentity p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [SumAntidiagonalSuccHbdTheory.shiftCoeff, SumAntidiagonalSuccHbdTheory.shiftEqWittVector]
      simp [aevalIdentity]

end WittVectorDegrees
