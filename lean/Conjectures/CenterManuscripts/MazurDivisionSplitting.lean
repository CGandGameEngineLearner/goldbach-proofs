import Mathlib

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
§5, v7.2, commit 6a1c1f1dbf, tex/query.tex. Task MazurDivisionSplitting.

This proof counts the fibers of the map to abscissae directly by the
pigeonhole principle, without constructing a system of representatives.
We use David Kurniadi Angdinata's Mathlib results
  AlgebraicGeometry.EllipticCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree (natDegree_preΨ'_le).
The final equality uses Polynomial.splits_iff_card_roots. -/

theorem Conjectures.CenterManuscripts.MazurDivisionSplitting : (by
  classical
  exact (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ n ∈ ([5,7] : List ℕ), ∀ (x y : ℚ) (h : E.toAffine.Nonsingular x y), n • (WeierstrassCurve.Affine.Point.some x y h : E.toAffine.Point) = 0 → Polynomial.eval x (E.preΨ' n) = 0) → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ n ∈ ([5,7] : List ℕ), ∀ f : (ZMod n × ZMod n) →+ E.toAffine.Point, Function.Injective f → (E.preΨ' n).Splits)) := by
  classical
  intro criterion E _ n hn f hf
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simp at hn
  letI : NeZero n := ⟨hn0⟩
  let S := (Finset.univ : Finset (ZMod n × ZMod n)).erase 0
  let R := (E.preΨ' n).roots.toFinset
  let T := R.image (fun x => ![x,(1 : ℚ)])
  let g := fun v => (f v).xRep
  have hmap : ∀ v ∈ S, g v ∈ T := by
    intro v hv
    have hv0 : f v ≠ 0 := fun h =>
      (Finset.mem_erase.mp hv).1 (hf (h.trans (map_zero f).symm))
    have ht : n • f v = 0 := by
      rw [← map_nsmul,ZModModule.char_nsmul_eq_zero n v,map_zero]
    unfold g
    cases h : f v with
    | zero => exact (hv0 h).elim
    | some x y hxy =>
      rw [h] at ht
      refine Finset.mem_image.mpr ⟨x,?_,rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
        (E.preΨ'_ne_zero (by exact_mod_cast hn0 : (n : ℚ) ≠ 0))).mpr
        (criterion E n hn x y hxy ht))
  have hcount : S.card ≤ T.card * 2 := by
    by_contra! hlt
    obtain ⟨x,_,hx⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hlt
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (lt_trans (by decide : 0 < 2) hx)
    apply (not_le_of_gt hx)
    refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := v) (b := -v))
    intro w hw
    have eq : (f w).xRep = (f v).xRep :=
      (Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hv).2.symm
    rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep eq with h | h
    · exact Finset.mem_insert.mpr (.inl (hf h))
    · rw [← map_neg] at h
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (hf h)))
  have hs : S.card = n^2 - 1 := by
    simp [S,Finset.card_erase_of_mem,Fintype.card_prod,ZMod.card,pow_two]
  have ht : T.card ≤ (E.preΨ' n).roots.card :=
    Finset.card_image_le.trans (Multiset.toFinset_card_le _)
  rw [hs] at hcount
  refine Polynomial.splits_iff_card_roots.mpr (le_antisymm (Polynomial.card_roots' _) ?_)
  refine (E.natDegree_preΨ'_le n).trans ?_
  split <;> omega
