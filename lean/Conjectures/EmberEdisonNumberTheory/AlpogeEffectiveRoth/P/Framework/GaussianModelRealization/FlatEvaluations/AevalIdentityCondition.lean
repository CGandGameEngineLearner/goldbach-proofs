module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory

variable {P : Type} [Fintype P]

def AevalIdentityCondition_2 (a : kroneckerMapTraceEnd) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, aevalIdentity_3 (x = n p) * c p

theorem AevalIdentityCondition_2.evalDistinct {a b : kroneckerMapTraceEnd} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ} (ha : AevalIdentityCondition_2 a n c)
    (hb : AevalIdentityCondition_2 b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.supportLeUniv (n p) ≤ b.supportLeUniv (n' p)) : a.ZXCondition b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (kroneckerMapTraceEnd.iffSubmonoid (aevalIdentityMemSubmonoid a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).evalDistinct
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (aevalIdentity_3 (∀ v, R v x _)), aevalIdentityIdentity_8, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := aevalIdentityIffP.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (aevalIdentityIffP.1 hK)
    exact hw p

theorem AevalIdentityCondition_2.recGt {a : kroneckerMapTraceEnd} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : AevalIdentityCondition_2 a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → EuclideanPlane) :
    AevalIdentityCondition_2 (a.recGt v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (aevalIdentityIdentity_5 _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((aevalIdentityIdentity_4 _ _).symm.trans (congrArg aevalIdentity_3 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem aevalIdentityIdentity_59 {a : ι → mvPolynomialMatrix A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h : ∀ i ω x, (a i).T ω x = aevalIdentity_3 (x = ψ i ω))
    (α : ι × A) (z) : (mvPolynomialMatrix.detEqFromCols a).T α z = aevalIdentity_3 (z = mvPolynomialMatrix.supIdentity a α.1 (ψ α.1 α.2)) := by
  simp only [mvPolynomialMatrix.supIdentityIdentity_2, h, mul_comm (aevalIdentity_3 (z = _)), aevalIdentityIdentity_8]

theorem adjoinIdentityGt_2 (s : ℝ) {b : κ → mvPolynomialMatrix A} {a : ι → mvPolynomialMatrix A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = aevalIdentity_3 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = aevalIdentity_3 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    AevalIdentityCondition_2 (adjoinIdentity s b a m)
      (fun p : κ × ι × A => Sum.rec (mvPolynomialMatrix.supIdentity b p.1 (φ p.1 p.2.2)) (mvPolynomialMatrix.supIdentity a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : aevalIdentity_3 (z = Sum.rec (mvPolynomialMatrix.supIdentity b k (φ k ω)) (mvPolynomialMatrix.supIdentity a i (ψ i ω))) =
      (mvPolynomialMatrix.detEqFromCols b).T (k, ω) (fun l => z (.inl l)) * (mvPolynomialMatrix.detEqFromCols a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((aevalIdentityIdentity_4 _ _).trans (congrArg₂ (· * ·) (aevalIdentityIdentity_59 hb _ _) (aevalIdentityIdentity_59 ha _ _)).symm)
    refine congrArg aevalIdentity_3 (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [adjoinIdentity, kroneckerMapTraceEnd.up, integralIdentityIdentity_2, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory
