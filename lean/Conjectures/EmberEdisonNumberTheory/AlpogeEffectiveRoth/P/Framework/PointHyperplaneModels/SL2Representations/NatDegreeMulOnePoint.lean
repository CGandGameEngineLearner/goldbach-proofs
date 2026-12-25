module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.Order

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory

variable {k : Type} [Field k] {ι : Type}

open Classical in
def vAdd_4 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if elimVAdd l f g = 0 then 0 else a - vAdd b (maxNatDegree f g) (elimVAdd l f g)

def vAdd_5 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, vAdd_4 (a v) (b v) (l v) f g + maxNatDegree f g

theorem stepBoundEqVAdd (a : ℕ) (b l : OnePoint k) (f g : k[X]) : stepBoundInProof_2 a b l f g = a - 2 * vAdd_4 a b l f g := by
  unfold stepBoundInProof_2 vAdd_4
  split_ifs
  · simp
  · omega

theorem vAddIdentity_13 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    stepBoundOnePoint a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * vAdd_5 a N b l f g := by
  simp only [stepBoundOnePoint, vAdd_5, stepBoundEqVAdd, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem natDegreeBound_20 (l : OnePoint k) (f g : k[X]) : (elimVAdd l f g).natDegree ≤ maxNatDegree f g :=
  natDegreeLeD_5 l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem cNeVAdd (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ mvPowerSeries_2 a N b l (vAdd_5 a N b l f g) (c * f) (c * g) := by
  classical
  have h : mvPowerSeries_2 (fun v => a v - vAdd_4 (a v) (b v) (l v) f g) N b l (maxNatDegree f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (aevalIff_9 (natDegreeBound_20 _ f g)).2 ?_⟩
    unfold vAdd_4
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, valueNeZero_86 _ N b, h.mul (natDegreeLeSum_2 _ N b) (fun v hvImpl => sumMembership_21 _ b hvImpl)
    fun v _ => by omega⟩

theorem sumLeVAdd (hb : Set.InjOn b N) (h : mvPowerSeries_2 a N b l D x y) (hNeInProof : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ vAdd_5 a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := cNeVAdd a N b l f g
  refine hs.infinitePlaceLeLogHeight hb h fun e => mul_ne_zero hc (sub_ne_zero.2 hNeInProof) ?_
  rw [← e]
  ring

theorem xEqMul (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem mulEqNatDegree {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    maxNatDegree (c * f) (c * g) = c.natDegree + maxNatDegree f g := by
  unfold maxNatDegree
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem vAddLeD_3 (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : mvPowerSeries_2 a N b l D (c * f) (c * g)) : vAdd_5 a N b l f g ≤ D := by
  have hD : c.natDegree + maxNatDegree f g ≤ D := mulEqNatDegree hc hfg ▸ max_le h.derivationRatFunc_2 h.valueEqZero_14
  obtain ⟨E, rfl⟩ : ∃ E, D = E + maxNatDegree f g := ⟨D - maxNatDegree f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have hvImpl : ∀ v ∈ N, AevalNormCondition (b v) E (vAdd_4 (a v) (b v) (l v) f g) c := fun v hvImpl => by
    unfold vAdd_4
    split_ifs with h0
    · exact onePoint_18 _ _ _
    · have h1 := (vAddIff (mulIdentity_346 (l v) c f g ▸ mul_ne_zero hc h0) (h.matrixIdentity_10 v)).1 (h.valuationBound_4 v hvImpl)
      rw [mulIdentity_346, vAddIdentity_2 _ hE (natDegreeBound_20 _ f g) hc h0] at h1
      exact (vAddIff hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := dEqNatDegree_2 _ b N hb hc hE hvImpl
  unfold vAdd_5
  omega

theorem vAddEqD (hb : Set.InjOn b N) (h : mvPowerSeries_2 a N b l D x y) (h' : mvPowerSeries_2 a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    vAdd_5 a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := xEqMul hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have hNeInProof : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := sumLeVAdd hb h' hNeInProof
  have h2 := vAddLeD_3 hb hfg hc h
  omega

theorem natDegreeEqAlgebraMap (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem aevalAevalIdentity_2 {u : k} (hu : u ≠ 0) (s t : k) : matrixIdentity_3 (u * s) (u * t) = matrixIdentity_3 s t := by
  unfold matrixIdentity_3
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem mulIdentity_283 {u : k} (hu : u ≠ 0) (f g : k[X]) : onePoint_4 (C u * f) (C u * g) = onePoint_4 f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [onePoint_4, maxNatDegree, natDegree_C_mul hu, aevalAevalIdentity_2 hu]
  | coe v => simp [onePoint_4, aevalAevalIdentity_2 hu]

theorem stepBoundUnfold (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |stepBoundInProof_2 a b l f g - stepBoundInProof_2 a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold stepBoundInProof_2
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory
