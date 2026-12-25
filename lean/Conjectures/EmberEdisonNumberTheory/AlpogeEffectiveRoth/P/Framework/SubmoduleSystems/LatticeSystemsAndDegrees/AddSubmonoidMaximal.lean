module

public import Mathlib

@[expose] public section

namespace ArithmeticProofFramework.AddSubmonoidNsmulMemTheory

variable {V : Type*} [AddCommGroup V]

def AddSubmonoidCondition_3 (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem AddSubmonoidCondition_3.indepNotMem {S : AddSubmonoid (V × ℝ)} (hS : AddSubmonoidCondition_3 S) :
    ∃ M, S ≤ M ∧ Maximal AddSubmonoidCondition_3 M := by
  refine zorn_le_nonempty₀ {M | AddSubmonoidCondition_3 M} (fun C hC hchain M hM => ?_) S hS
  refine ⟨sSup C, fun t ht => ?_, fun N hN => le_sSup hN⟩
  obtain ⟨N, hN, hNormEqLtOfLeOfLt⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨M, hM⟩ hchain.directedOn).1 ht
  exact hC hN t hNormEqLtOfLeOfLt

theorem addIdentity_372 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AddSubmonoidCondition_3 M) {x : V × ℝ} (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hSphereMembership : ¬ AddSubmonoidCondition_3 (M ⊔ AddSubmonoid.multiples x) := fun h =>
    hx (hM.le_of_ge h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.mem_multiples x)))
  simp only [AddSubmonoidCondition_3, not_forall, not_le] at hSphereMembership
  obtain ⟨ε, hmem, hε⟩ := hSphereMembership
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsum⟩ := AddSubmonoid.mem_sup.1 hmem
  refine ⟨s, hs, k, Nat.pos_of_ne_zero ?_, ε, hε, hsum⟩
  rintro rfl
  have hs0 : s = (0, ε) := by simpa using hsum
  exact absurd (hM.prop ε (hs0 ▸ hs)) (not_le.2 hε)

theorem xMembership_27 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AddSubmonoidCondition_3 M) (x : V × ℝ) : x ∈ M ∨ -x ∈ M := by
  by_contra hnot
  obtain ⟨hx, hx'⟩ := not_or.1 hnot
  obtain ⟨s, hs, k, hk, ε, hε, h⟩ := addIdentity_372 hM hx
  obtain ⟨s', hs', k', hk', ε', hε', h'⟩ := addIdentity_372 hM hx'
  have hsum : k' • s + k • s' = (0, k' * ε + k * ε') := by
    calc k' • s + k • s' = k' • (s + k • x) + k • (s' + k' • -x) := by
          rw [smul_add, smul_add, smul_neg, smul_neg, smul_comm k k' x]; abel
      _ = (0, k' * ε + k * ε') := by rw [h, h']; simp
  have hle := hM.prop _ (hsum ▸ M.add_mem (M.nsmul_mem hs k') (M.nsmul_mem hs' k))
  have hpos : (0 : ℝ) < k' * ε + k * ε' := by positivity
  exact absurd hle (not_le.2 hpos)

theorem AddSubmonoidCondition_3.addNonpos {M : AddSubmonoid (V × ℝ)} (hM : AddSubmonoidCondition_3 M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using M.add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : AddSubmonoidCondition_3 M) (hallImpl : ∀ v, ∃ t, (v, t) ∈ M)
include hM hallImpl

theorem eRealLeTop {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := hallImpl (-v)
  exact le_csSup ⟨-t', fun u hu => by linarith [hM.addNonpos hu ht']⟩ h

omit hM in
theorem topLeR {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  have hvImpl : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le (hallImpl v) fun t ht => by linarith [h t t' ht ht']
  have hw : top M w ≤ r - top M v := csSup_le (hallImpl w) fun t' ht' => by linarith [hvImpl t' ht']
  linarith

theorem topBound_16 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  topLeR hallImpl fun _ _ h h' => eRealLeTop hM hallImpl (M.add_mem h h')

end Top

theorem topIdentity_43 {M : AddSubmonoid (V × ℝ)} (hM : Maximal AddSubmonoidCondition_3 M) (hallImpl : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 := topLeR hallImpl fun _ _ h h' => hM.prop.addNonpos h h'
  have hgeImpl : -top M (-v) ≤ top M v := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases xMembership_27 hM (v, t) with h | h
    · exact absurd (eRealLeTop hM.prop hallImpl h) (not_le.2 ht)
    · linarith [eRealLeTop hM.prop hallImpl (v := -v) (t := -t) h]
  linarith

theorem AddSubmonoidCondition_3.existsLogLogPos {S : AddSubmonoid (V × ℝ)} (hS : AddSubmonoidCondition_3 S) (hallImpl : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.indepNotMem
  have hImpIdentity_2 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (hallImpl v).imp fun t ht => hSM ht
  have haddImpl : ∀ v w, top M (v + w) = top M v + top M w := fun v w => by
    have h₁ := topBound_16 hM.prop hImpIdentity_2 v w
    have h₂ := topBound_16 hM.prop hImpIdentity_2 (-v) (-w)
    rw [← neg_add, topIdentity_43 hM hImpIdentity_2, topIdentity_43 hM hImpIdentity_2, topIdentity_43 hM hImpIdentity_2] at h₂
    linarith
  exact ⟨AddMonoidHom.mk' (top M) haddImpl, fun v t h => eRealLeTop hM.prop hImpIdentity_2 (hSM h)⟩

end ArithmeticProofFramework.AddSubmonoidNsmulMemTheory
