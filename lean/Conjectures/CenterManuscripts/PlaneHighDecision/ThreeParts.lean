import Conjectures.CenterManuscripts.PlaneHighDecision.Plane

namespace Conjectures.CenterManuscripts.PlaneHighAux

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def correctable (K : Type*) [Field K] [Algebra K F] (t z : F) : Prop :=
  ∃ b : F, regular K t⁻¹ b ∧ regular K t (z - b)

theorem correctable_iff (K : Type*) [Field K] [Algebra K F] (t z : F) :
    correctable K t z ↔ decomposes (chart K t) (chart K t⁻¹) z := by
  constructor
  · rintro ⟨b, hb, ha⟩
    exact ⟨z - b, b, (regular_iff K _ _).mp ha, (regular_iff K _ _).mp hb,
      (sub_add_cancel _ _).symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, (regular_iff K _ _).mpr hb, by simpa using (regular_iff K _ _).mpr ha⟩

theorem correctable_smul {t z : F} (h : correctable K t z) (c : K) :
    correctable K t (c • z) := by
  obtain ⟨b, hb, ha⟩ := h
  refine ⟨c • b, ?_, ?_⟩
  · intro V hK ht
    rw [Algebra.smul_def]
    exact V.mul_mem _ _ (hK c) (hb V hK ht)
  · intro V hK ht
    rw [← smul_sub, Algebra.smul_def]
    exact V.mul_mem _ _ (hK c) (ha V hK ht)

theorem second_part {t z w : F} (hz : ¬correctable K t z)
    (h : ¬independentClasses (chart K t) (chart K t⁻¹) K z w) :
    ∃ c : K, correctable K t (c • z + w) := by
  by_contra hn
  apply h
  intro c d hcd
  have hs := (correctable_iff K _ _).mpr hcd
  by_cases hd : d = 0
  · refine ⟨?_, hd⟩
    by_contra hc
    have he := correctable_smul hs c⁻¹
    rw [hd, zero_smul, add_zero, inv_smul_smul₀ hc] at he
    exact hz he
  · have he := correctable_smul hs d⁻¹
    rw [smul_add, inv_smul_smul₀ hd, smul_smul] at he
    exact (hn ⟨_, he⟩).elim

theorem three_parts {t z₁ z₂ z₃ : F} (ht : Transcendental K t)
    (h₁ : overlap K t z₁) (h₂ : overlap K t z₂) (h₃ : overlap K t z₃)
    (hn : ¬obstructionCert K F) :
    correctable K t z₁ ∨
      ∃ c d : K, correctable K t (c • z₁ + z₂) ∧ correctable K t (d • z₁ + z₃) := by
  by_cases h : correctable K t z₁
  · exact Or.inl h
  · obtain ⟨c, hc⟩ := second_part h (w := z₂) fun hi => hn ⟨_, _, _, ht, h₁, h₂, hi⟩
    obtain ⟨d, hd⟩ := second_part h (w := z₃) fun hi => hn ⟨_, _, _, ht, h₁, h₃, hi⟩
    exact Or.inr ⟨c, d, hc, hd⟩

end Conjectures.CenterManuscripts.PlaneHighAux
