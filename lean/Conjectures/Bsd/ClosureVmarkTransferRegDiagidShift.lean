import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

set_option maxHeartbeats 3200000 in
theorem Conjectures.Bsd.ClosureVmarkTransferRegDiagidShift : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ}, s ⊆ t → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid A → Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v → Conjectures.Bsd.RadcomMegaC04C06.RFPacketRat (Conjectures.Bsd.RadcomMegaC04C06.pktRf q A) (Conjectures.Bsd.RadcomMegaC04C06.pktPacket q A v)) → ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.RFPacketRat (Conjectures.Bsd.RadcomMegaC04C06.pktRf (q.shift (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s))) A) (Conjectures.Bsd.RadcomMegaC04C06.pktPacket (q.shift (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s))) A v)) := by
  intro W _ P _ E q s t hst hreg A v hA hv
  have diagid_inputs : (∀ {s : Finset ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid (Conjectures.Bsd.SeedC03.HMat.diagId s) ∧ Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal (Conjectures.Bsd.SeedC03.HMat.diagId s) ∧ (Conjectures.Bsd.SeedC03.HMat.diagId s).PosDefOn s) := by
    intro s
    have quad_eq : ∀ x : Conjectures.Bsd.SeedC03.QCol ℕ, (Conjectures.Bsd.SeedC03.HMat.diagId s).quad x =
        ∑ i ∈ s, (star (x.toMatrix i ()) * x.toMatrix i ()).re := by
      intro x
      have entry : ∀ i j : ℕ, (Conjectures.Bsd.SeedC03.HMat.diagId s) i j =
          if i ∈ s ∧ i = j then 1 else 0 := by
        intro i j
        simp [Conjectures.Bsd.SeedC03.HMat.diagId, Conjectures.Bsd.SeedC03.QMat.diagId]
      have hmul : ∀ k : ℕ, (Conjectures.Bsd.SeedC03.QMat.adj x * (Conjectures.Bsd.SeedC03.HMat.diagId s).mat).toMatrix () k =
          if k ∈ s then star (x.toMatrix k ()) else 0 := by
        intro k
        rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
        simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, entry]
        by_cases hk : k ∈ s
        · rw [if_pos hk, finsum_eq_single _ k (fun k1 hk1 => by
            simp [show ¬(k1 ∈ s ∧ k1 = k) from fun h => hk1 h.2])]
          simp [hk]
        · rw [if_neg hk]
          apply finsum_eq_zero_of_forall_eq_zero
          intro k1
          by_cases h : k1 ∈ s ∧ k1 = k
          · exact absurd (h.2 ▸ h.1) hk
          · simp [h]
      simp only [Conjectures.Bsd.SeedC03.HMat.quad, Conjectures.Bsd.SeedC03.QMat.tr]
      rw [finsum_eq_single _ () (fun i hi => absurd (Subsingleton.elim i ()) hi),
        Conjectures.Bsd.SeedC03.QMat.mul_apply]
      simp only [hmul]
      rw [finsum_eq_sum_of_support_subset _ (fun k hk => by
        simp only [Function.mem_support, ne_eq] at hk
        by_cases hks : k ∈ s
        · exact hks
        · simp [hks] at hk)]
      have re_sum : ∀ (t : Finset ℕ) (f : ℕ → Quaternion ℝ),
          (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
        intro t f
        induction t using Finset.induction with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]; simp
      rw [re_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
    have entry : ∀ i j : ℕ, (Conjectures.Bsd.SeedC03.HMat.diagId s) i j = if i ∈ s ∧ i = j then 1 else 0 := by
      intro i j
      simp [Conjectures.Bsd.SeedC03.HMat.diagId, Conjectures.Bsd.SeedC03.QMat.diagId]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨fun i j nz => ?_, fun i j nz => ?_⟩, fun i j => ?_⟩
      · rw [entry] at nz
        by_cases h : i ∈ s ∧ i = j
        · exact h.1
        · simp [h] at nz
      · rw [entry] at nz
        by_cases h : i ∈ s ∧ i = j
        · exact h.2 ▸ h.1
        · simp [h] at nz
      · rw [entry]
        split <;> simp
    · intro i j hij
      rw [entry]
      simp [hij]
    · intro x hx hx0
      rw [quad_eq]
      apply Finset.sum_pos'
      · intro i _
        rw [Quaternion.star_mul_self]
        simp [Quaternion.normSq_nonneg]
      · obtain ⟨i, hi⟩ : ∃ i, x.toMatrix i () ≠ 0 := by
          by_contra h
          push_neg at h
          apply hx0
          apply Conjectures.Bsd.SeedC03.QMat.ext
          intro i j
          cases j
          simp [h i]
        refine ⟨i, hx hi, ?_⟩
        rw [Quaternion.star_mul_self]
        simp
        exact lt_of_le_of_ne Quaternion.normSq_nonneg (by
          intro h
          apply hi
          exact Quaternion.normSq_eq_zero.mp h.symm)
  have hB : (Conjectures.Bsd.SeedC04.WallDom.rat (t \ s)).Valid (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)) := diagid_inputs.1
  have addvalid : ∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A →
      (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) + A) := by
    intro A hA
    refine ⟨⟨fun i j nz => ?_, fun i j nz => ?_⟩,
      fun i j => add_mem (hB.2 i j) (hA.2 i j)⟩
    · by_cases e : Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) i j = 0
      · have : A i j ≠ 0 := by
          intro e'; apply nz; show Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) i j + A i j = 0; rw [e, e', add_zero]
        exact hst (hA.1.1 this)
      · exact (Finset.mem_sdiff.mp (hB.1.1 e)).1
    · by_cases e : Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) i j = 0
      · have : A i j ≠ 0 := by
          intro e'; apply nz; show Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) i j + A i j = 0; rw [e, e', add_zero]
        exact hst (hA.1.2 this)
      · exact (Finset.mem_sdiff.mp (hB.1.2 e)).1
  have rowmono : ∀ {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v →
      Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
    intro v hv
    cases hv with
    | axis hi => exact .axis (hst hi)
    | pair hi hj hne hz => exact .pair (hst hi) (hst hj) hne hz
  exact hreg (addvalid hA) (rowmono hv)
