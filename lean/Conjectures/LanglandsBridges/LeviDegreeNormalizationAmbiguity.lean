import Mathlib

theorem Conjectures.LanglandsBridges.LeviDegreeNormalizationAmbiguity : (by
  classical
  exact
    ∀ (W H : Type) [Group W] [Group H] (d : W →* Multiplicative ℤ)
      (a : W →* H) (t : W) (b c : H),
      d t = Multiplicative.ofAdd 1 →
      (∀ w, Commute b (a w)) → (∀ w, Commute c (a w)) → Commute b c →
      let twist := fun (x : H) w => x ^ (-(d w).toAdd) * a w
      (Set.range (twist b)).Finite →
      Iff (Set.range (twist c)).Finite
        (∃ m : ℕ, 0 < m ∧ ∀ w, (m : ℤ) ∣ (d w).toAdd → twist b w = twist c w) ∧
      Iff (Set.range (twist c)).Finite (IsOfFinOrder (b * c⁻¹))) := by
  intro W H _ _ d a t b c ht _ _ hbc twist hf
  let x := b*c⁻¹
  have eq (w) : twist c w * (twist b w)⁻¹ = x ^ (d w).toAdd := by
    unfold twist x
    rw [mul_inv_rev,← mul_assoc,mul_assoc _ (a w),mul_inv_cancel,mul_one,zpow_neg,zpow_neg,inv_inv]
    rw [← inv_zpow,← (hbc.inv_right.zpow_zpow (d w).toAdd (d w).toAdd).eq, hbc.inv_right.mul_zpow]
  have h : (Set.range (twist c)).Finite ↔ IsOfFinOrder x := by
    constructor
    · intro hc
      have hfin : (Set.range fun n : ℕ => x ^ n).Finite := by
        apply ((hc.prod hf).image (fun p => p.1*p.2⁻¹)).subset
        rintro _ ⟨n,rfl⟩
        exact ⟨(twist c (t^n),twist b (t^n)),⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,by dsimp only;rw [eq];simp [ht]⟩
      by_contra hn
      haveI := hfin.to_subtype
      exact Set.infinite_univ (α := ℕ) (Set.finite_univ_iff.mpr
        (Finite.of_injective (fun n : ℕ => (⟨x^n,n,rfl⟩ : Set.range fun j : ℕ => x^j))
          (fun i j e => (pow_inj_iff_of_orderOf_eq_zero (orderOf_eq_zero_iff.mpr hn)).mp (congrArg Subtype.val e))))
    · intro hx
      haveI : Finite (Subgroup.zpowers x) := Finite.of_equiv _ (finEquivZPowers hx)
      apply (((Set.toFinite (Subgroup.zpowers x : Set H)).prod hf).image (fun p => p.1*p.2)).subset
      rintro _ ⟨w,rfl⟩
      exact ⟨(x^(d w).toAdd,twist b w),⟨Subgroup.zpow_mem_zpowers _ _,Set.mem_range_self _⟩,by simp [← eq]⟩
  refine ⟨h.trans ?_,h⟩
  rw [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨m,hm,he⟩
    refine ⟨m,hm,fun w hw => ?_⟩
    apply Eq.symm
    rw [← mul_inv_eq_one,eq]
    obtain ⟨n,hn⟩ := hw
    rw [hn,zpow_mul,zpow_natCast,he,one_zpow]
  · rintro ⟨m,hm,he⟩
    refine ⟨m,hm,?_⟩
    have hh := eq (t^m)
    rw [he _ (by simp [ht]),mul_inv_cancel] at hh
    simpa [ht] using hh.symm
