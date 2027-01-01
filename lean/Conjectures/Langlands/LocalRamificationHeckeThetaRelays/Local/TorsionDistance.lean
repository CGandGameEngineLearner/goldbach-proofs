import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.BinomialBound
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.PrimitiveTorsion

namespace LanglandsBCKit.LocalInterfaces

/-! Compare conjugate branches at the last nonzero radius.
Before their first meeting, distances are raised to the residue
power except at the very last step. -/

noncomputable section
namespace LanglandsBCLocal.Local.TorsionOrbit

open ValuativeRel Tower
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [Algebra K E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)] [FiniteDimensional K E]
  {π : K} {x : ℕ → E} {d : ℕ} (o : TorsionOrbit π x d)
  (s : E ≃ₐ[K] E)
include o

theorem linearPart {k : ℕ} (hk : k ≤ d) (hne : s (x k) ≠ x k) :
    valuation E (s (x (k+1)) - x (k+1) - (s (x k) - x k)^residueSize K) =
      valuation E (x d) ^ (residueSize K - 1) * valuation E (s (x k) - x k) := by
  have hx := o.small hk
  have hb := (valuation E).map_sub_le (preserves s _ hx.le) hx.le
  have hb' := binomialBound o.base hx hb (sub_ne_zero.mpr hne)
  have hv : valuation E (algebraMap K E π) = valuation E (x d) ^ (residueSize K - 1) := by
    rw [o.terminal,Valuation.map_neg,map_pow]
  rw [← hv, ← map_mul]
  apply (valuation E).map_eq_of_sub_lt
  rw [map_mul,o.step k hk,map_add,map_mul,map_pow,s.commutes]
  convert hb' using 2
  ring

theorem far {k : ℕ} (hk : k ≤ d)
    (h : valuation E (x d) < valuation E (s (x k) - x k)) :
    valuation E (s (x (k+1)) - x (k+1)) = valuation E (s (x k) - x k) ^ residueSize K := by
  have hp := zero_le.trans_lt h
  have hn := sub_ne_zero.mp ((valuation E).pos_iff.mp hp)
  rw [← map_pow]
  apply (valuation E).map_eq_of_sub_lt
  rw [o.linearPart s hk hn,map_pow]
  have ht := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le
    (Nat.sub_pos_of_lt (residueSizeGt K)).ne') hp
  rwa [← pow_succ,Nat.sub_add_cancel (residueSizeGt K).le] at ht

theorem separated {k : ℕ} (hk : k ≤ d) (hne : s (x k) ≠ x k) :
    valuation E (x d) ≤ valuation E (s (x k) - x k) := by
  have hq := residueSizeGt K
  have step : ∀ j ≤ d, s (x j) ≠ x j →
      valuation E (s (x j) - x j) < valuation E (x d) →
      s (x (j+1)) ≠ x (j+1) ∧
      valuation E (s (x (j+1)) - x (j+1)) < valuation E (x d) := by
    intro j hj ne hs
    have hp := (valuation E).pos_iff.mpr (sub_ne_zero.mpr ne)
    have h := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hs zero_le (Nat.sub_pos_of_lt hq).ne') hp
    rw [← pow_succ, Nat.sub_add_cancel hq.le] at h
    have he := o.linearPart s hj ne
    have hn : s (x (j+1)) ≠ x (j+1) := by
      intro eq
      rw [eq,sub_self,zero_sub,Valuation.map_neg,map_pow] at he
      exact h.ne he
    refine ⟨hn,?_⟩
    have hl := (mul_lt_of_lt_one_left hp
      (pow_lt_one₀ zero_le (o.small le_rfl) (Nat.sub_pos_of_lt hq).ne')).trans hs
    have ht := (valuation E).map_add_lt (he.trans_lt hl)
      (show valuation E ((s (x j) - x j)^residueSize K) < _ by rw [map_pow]; exact h.trans hl)
    simpa only [sub_add_cancel] using ht
  induction hk using Nat.decreasingInduction with
  | self =>
    by_contra! lt
    exact (step d le_rfl hne lt).1 (by rw [o.zero,map_zero])
  | of_succ j hj ih =>
    by_contra! lt
    obtain ⟨hn,ht⟩ := step j hj.le hne lt
    exact ht.not_ge (ih hn)

theorem power {k : ℕ} (hk : k ≤ d) (hne : s (x k) ≠ x k) :
    valuation E (s (x k) - x k) = valuation E (s (x 0) - x 0) ^ (residueSize K ^ k) := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hn : s (x j) ≠ x j := by
      intro he
      apply hne
      rw [o.step j (Nat.le_of_lt hk),map_add,map_mul,s.commutes,map_pow,he]
    have hf : valuation E (x d) < valuation E (s (x j) - x j) := by
      refine (o.separated s (Nat.le_of_lt hk) hn).lt_of_ne ?_
      intro he
      have h := o.linearPart s (Nat.le_of_lt hk) hn
      rw [← he, ← pow_succ,Nat.sub_add_cancel (residueSizeGt K).le] at h
      have h' := (valuation E).map_add_le h.le
        (show valuation E ((s (x j) - x j)^residueSize K) ≤ _ by rw [map_pow,← he])
      rw [sub_add_cancel] at h'
      have ht := pow_lt_pow_right_of_lt_one₀ ((valuation E).pos_iff.mpr o.last)
        (o.small le_rfl) (residueSizeGt K)
      rw [pow_one] at ht
      exact (h'.trans_lt ht).not_ge (o.separated s hk hne)
    rw [o.far s (Nat.le_of_lt hk) hf,ih (Nat.le_of_lt hk) hn,pow_succ,pow_mul]

theorem meet {j : ℕ} (hj : j ≤ d + 1) (hfix : s (x j) = x j) :
    valuation E (s (x 0) - x 0) ≤ valuation E (x 0) ^ (residueSize K ^ (d+1-j)) := by
  induction j with
  | zero => rw [hfix,sub_self,map_zero]; exact zero_le
  | succ j ih =>
    have hle : j ≤ d := Nat.le_of_succ_le_succ hj
    by_cases he : s (x j) = x j
    · apply (ih (Nat.le_of_lt hj) he).trans
      exact pow_le_pow_of_le_one zero_le (o.small (Nat.zero_le _)).le
        (pow_le_pow_right₀ (residueSizeGt K).le (by omega))
    have h : valuation E (s (x j) - x j) ≤ valuation E (x d) := by
      by_contra! lt
      have e := o.far s hle lt
      rw [hfix,sub_self,map_zero] at e
      exact (pow_ne_zero _ ((valuation E).pos_iff.mpr (sub_ne_zero.mpr he)).ne') e.symm
    rw [o.power s hle he,o.values le_rfl] at h
    apply (pow_le_pow_iff_left₀ zero_le zero_le
      (pow_ne_zero j (Nat.zero_lt_of_lt (residueSizeGt K)).ne')).mp
    rwa [← pow_mul,← pow_add,show d+1-(j+1)+j=d by omega]

theorem threshold {k i : ℕ} (hk : k ≤ d) (lo : residueSize K ^ k ≤ i)
    (hi : i < residueSize K ^ (k+1))
    (hπ : valuation E (x 0) = uniformizer E) :
    valuation E (s (x 0) - x 0) ≤ uniformizer E ^ (i+1) ↔ s (x (d-k)) = x (d-k) := by
  rw [← hπ]
  constructor
  · intro ht
    by_contra he
    have h := o.separated s (Nat.sub_le d k) he
    rw [o.power s (Nat.sub_le d k) he, o.values le_rfl] at h
    have hp : valuation E (s (x 0) - x 0) < valuation E (x 0) ^ (residueSize K ^ k) :=
      ht.trans_lt (pow_lt_pow_right_of_lt_one₀ ((valuation E).pos_iff.mpr
        (o.nonzero (Nat.zero_le _))) (o.small (Nat.zero_le _)) (Nat.lt_succ_of_le lo))
    have hh := pow_lt_pow_left₀ hp zero_le
      (pow_ne_zero (d-k) (Nat.zero_lt_of_lt (residueSizeGt K)).ne')
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le hk] at hh
    exact hh.not_ge h
  · intro h
    have e := o.meet s (show d-k ≤ d+1 by omega) h
    rw [show d+1-(d-k)=k+1 by omega] at e
    exact e.trans (pow_le_pow_of_le_one zero_le (o.small (Nat.zero_le _)).le hi)

end LanglandsBCLocal.Local.TorsionOrbit
end

end LanglandsBCKit.LocalInterfaces
