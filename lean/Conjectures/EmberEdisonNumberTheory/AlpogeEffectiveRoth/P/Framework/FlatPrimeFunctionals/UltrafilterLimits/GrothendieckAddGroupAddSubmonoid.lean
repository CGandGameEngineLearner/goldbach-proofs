module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.CiInfLeCondition

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory

open Algebra

variable {M : Type*} [AddCommMonoid M]

def ValuationSubmonoidCondition (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem ValuationSubmonoidCondition.reflImpl (q : M → ℝ) (a : M) : ValuationSubmonoidCondition q a a 0 := fun u => by simp

theorem ValuationSubmonoidCondition.add (h : ValuationSubmonoidCondition q a b c) (h' : ValuationSubmonoidCondition q a' b' c') : ValuationSubmonoidCondition q (a + a') (b + b') (c + c') := fun u => by
  have h₁ := h (a' + u)
  have h₂ := h' (b + u)
  rw [add_left_comm a', add_left_comm b'] at h₂
  rw [add_assoc, add_assoc]
  linarith

theorem ValuationSubmonoidCondition.mulOneInProof (h : ValuationSubmonoidCondition q a b c) (z : M) : ValuationSubmonoidCondition q (z + a) (z + b) c := by
  simpa using (ValuationSubmonoidCondition.reflImpl q z).add h

theorem grothendieckAddGroupIffAdd : GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists (x := a) (y := b)).trans (by simp)

theorem degIdentity_4 (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj ξ
  exact ⟨a, b, h⟩

theorem vLeH (hMulLeAdd_2 : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ} (hw : ∀ u, q u + r ≤ q (w + u))
    (h : ValuationSubmonoidCondition q (a + w) w c) : q a ≤ c := by
  have iter : ∀ n : ℕ, q (w + n • a) ≤ q w + n * c := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (n • a)
      rw [succ_nsmul', ← add_assoc, add_comm w a]
      push_cast
      linarith
  have pow : ∀ k : ℕ, 2 ^ k * q a ≤ q (2 ^ k • a) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hMulLeAdd_2 (2 ^ k • a)
      rw [pow_succ' 2 k, pow_succ' 2 k, mul_smul, two_smul]
      linarith
  by_contra hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hk
  have h₁ := iter (2 ^ k)
  push_cast at h₁
  linarith [pow k, hw (2 ^ k • a)]

theorem grothendieckAddGroupBound (hsub : ∀ a b, q (a + b) ≤ q a + q b) (hMulLeAdd_2 : ∀ a, 2 * q a ≤ q (a + a))
    (hlowImpl : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, CiInfLeCondition p ∧
      (∀ a b c, ValuationSubmonoidCondition q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  let S : GrothendieckAddGroup M → Set ℝ := fun ξ =>
    {c | ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ ValuationSubmonoidCondition q a b c}
  have hNeInProof : ∀ ξ, (S ξ).Nonempty := fun ξ => by
    obtain ⟨a, b, h⟩ := degIdentity_4 ξ
    obtain ⟨r, hr⟩ := hlowImpl b
    exact ⟨q a - r, a, b, h, fun u => by linarith [hsub a u, hr u]⟩
  have haddImpl : ∀ ξ η, ∀ c ∈ S ξ, ∀ c' ∈ S η, c + c' ∈ S (ξ + η) := by
    rintro ξ η c ⟨a, b, h, hr⟩ c' ⟨a', b', h', hr'⟩
    exact ⟨a + a', b + b', by rw [map_add, map_add, ← h, ← h', add_add_add_comm], hr.add hr'⟩
  have hzeroImpl : ∀ c ∈ S 0, 0 ≤ c := by
    rintro c ⟨a, b, h, hr⟩
    obtain ⟨z, hz⟩ := grothendieckAddGroupIffAdd.1 ((zero_add _).symm.trans h)
    have := hr.mulOneInProof z 0
    rw [hz] at this
    linarith
  have hb : ∀ ξ, BddBelow (S ξ) := fun ξ => by
    obtain ⟨c', hc'⟩ := hNeInProof (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := haddImpl _ _ c hc c' hc'
    rw [add_neg_cancel] at this
    linarith [hzeroImpl _ this]
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_, fun a b c h => ?_, fun a => ?_⟩
  · have h : ∀ c ∈ S ξ, sInf (S (ξ + η)) - c ≤ sInf (S η) := fun c hc =>
      le_csInf (hNeInProof _) fun c' hc' => by linarith [csInf_le (hb _) (haddImpl _ _ c hc c' hc')]
    have : sInf (S (ξ + η)) - sInf (S η) ≤ sInf (S ξ) := le_csInf (hNeInProof _) fun c hc => by linarith [h c hc]
    linarith
  · exact csInf_le (hb _) ⟨a, b, sub_add_cancel _ _, h⟩
  · refine le_csInf (hNeInProof _) ?_
    rintro c ⟨a', b, h, hr⟩
    rw [← map_add] at h
    obtain ⟨z, hz⟩ := grothendieckAddGroupIffAdd.1 h
    obtain ⟨r, hw⟩ := hlowImpl (z + b)
    refine vLeH hMulLeAdd_2 hw ?_
    rw [add_left_comm, hz]
    exact hr.mulOneInProof z

def adjoinLeSubmodule (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section adjoinLeSubmodule
variable {X : AddSubmonoid (M × ℝ)} (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem addBound_336 (a : M) {x : M × ℝ} (hx : x ∈ X) : adjoinLeSubmodule X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem ValuationSubmonoidCondition.adjoinLeSubmodule (h : ValuationSubmonoidCondition q a b c) : ValuationSubmonoidCondition (adjoinLeSubmodule X q) a b c := fun u => by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun x => ?_
  have h₁ := addBound_336 hb (a + u) x.2
  have h₂ := h (u + x.1.1)
  rw [← add_assoc, ← add_assoc] at h₂
  linarith

theorem addBound_151 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    adjoinLeSubmodule X q (a + b) ≤ adjoinLeSubmodule X q a + adjoinLeSubmodule X q b := by
  refine le_ciInf_add_ciInf fun x y => (addBound_336 hb _ (X.add_mem x.2 y.2)).trans ?_
  have := hsub (a + x.1.1) (b + y.1.1)
  rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]
  linarith

theorem mulLeAdd_18 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (hMulLeAdd_2 : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * adjoinLeSubmodule X q a ≤ adjoinLeSubmodule X q (a + a) := by
  refine le_ciInf fun x => ?_
  have h₁ := addBound_336 hb a x.2
  have h₂ := hMulLeAdd_2 (a + x.1.1)
  have h₃ := hsub (a + a + x.1.1) x.1.1
  rw [add_add_add_comm, ← add_assoc] at h₂
  linarith [hX _ x.2]

theorem addBound_170 {x : M × ℝ} (hx : x ∈ X) (u : M) : adjoinLeSubmodule X q u + x.2 ≤ adjoinLeSubmodule X q (x.1 + u) := by
  refine le_ciInf fun y => ?_
  have := addBound_336 hb u (X.add_mem hx y.2)
  rw [Prod.fst_add, Prod.snd_add, ← add_assoc, add_comm u] at this
  linarith

end adjoinLeSubmodule

end ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory
