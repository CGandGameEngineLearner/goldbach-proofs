import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyProbeLoss :
    (∀ (G : Conjectures.Bsd.SeedC07.QGroup) (a : ℕ) (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ (ι : Type) [Fintype ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ) (p : ι → Conjectures.Bsd.LowerWaveFV1.Packet), 0 ≤ S.v B' k ∧ (∀ t : ℝ, 0 ≤ t → S.v (B'.aug p) (Conjectures.Bsd.LowerWaveFV1.vaug k t) ≤ t * S.v B' k) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ S.probeLoss B' k p t) ∧ S.probeLoss B' k p 0 = 0 ∧ (∀ t : ℝ, 0 ≤ t → S.probeLoss B' k p t ≤ t * S.v B' k) ∧ (∀ s t : ℝ, 0 ≤ s → s ≤ t → S.probeLoss B' k p s ≤ S.probeLoss B' k p t) ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |S.probeLoss B' k p t - S.probeLoss B' k p s| ≤ |t - s| * S.v B' k) := by
  classical
  intro G a S _
  intro ι _ B' k p
  have hlsc : ∀ {κ : Type} (C : Edges κ Packet),
      (ProfileEdges.ofPackets C G).Lsc := by
    intro κ C i j
    exact Sky.Basic.regular_lsc (S := S)
      (Sky.Basic.regular_profile (S := S) (C i j))
  have hvnonneg : 0 ≤ S.v B' k :=
    Sky.Basic.nonneg (S := S) _ _
  have haug0 : S.v (B'.aug p) (vaug k 0) = 0 := by
    apply le_antisymm _ (Sky.Basic.nonneg (S := S) _ _)
    have hbound := Sky.Basic.bound (S := S) (hlsc (B'.aug p)) (vaug k 0)
    refine hbound.trans_eq ?_
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr ()))
    simp [vaug]
  have herase : S.vol ((ProfileEdges.ofPackets (B'.aug p) G).erase
        (Sum.inr ())) (verase (vaug k 0) (Sum.inr ())) = S.v B' k := by
    obtain ⟨e, he⟩ : ∃ e : ι ≃ {j : ι ⊕ Unit // j ≠ Sum.inr ()},
        ∀ i, (e i).1 = Sum.inl i :=
      ⟨Equiv.mk (fun i => ⟨Sum.inl i, by simp⟩)
        (fun j => (match hj : j.1 with
            | Sum.inl i => i
            | Sum.inr u => (j.2 (by rw [hj])).elim))
        (fun i => rfl)
        (fun j => by
          obtain ⟨j, hj⟩ := j
          cases j with
          | inl i => rfl
          | inr u => cases u; exact (hj rfl).elim), fun i => rfl⟩
    have hsub : ((ProfileEdges.ofPackets (B'.aug p) G).erase
        (Sum.inr ())).submatrix e = ProfileEdges.ofPackets B' G := by
      have htofun : (((ProfileEdges.ofPackets (B'.aug p) G).erase
          (Sum.inr ())).submatrix e).toFun =
          (ProfileEdges.ofPackets B' G).toFun := by
        funext i j
        show ((B'.aug p) (e i).1 (e j).1).profile G = (B' i j).profile G
        rw [he i, he j]
        rfl
      exact Eq.mp (ProfileEdges.mk.injEq _ _ _ _).symm htofun
    have hfun : (verase (vaug k 0) (Sum.inr ())) ∘ e = k := by
      funext i
      show vaug k 0 (e i).1 = k i
      rw [he i]
      rfl
    have hre := Sky.Basic.reindex (S := S)
      (E := (ProfileEdges.ofPackets (B'.aug p) G).erase (Sum.inr ()))
      (by intro i j
          exact Sky.Basic.regular_lsc (S := S)
            (Sky.Basic.regular_profile (S := S) ((B'.aug p) i.1 j.1)))
      e (verase (vaug k 0) (Sum.inr ()))
    rw [hsub, hfun] at hre
    exact hre.symm
  have haugle : ∀ t : ℝ, 0 ≤ t →
      S.v (B'.aug p) (vaug k t) ≤ t * S.v B' k := by
    intro t ht
    have hsec := (Sky.Basic.secant (S := S) (hlsc (B'.aug p))
      (vaug k 0) (Sum.inr ()) ht).2
    rw [herase] at hsec
    have hfun : vaug k 0 + atOne (Sum.inr ()) t = vaug k t := by
      funext j
      cases j with
      | inl i => simp [vaug, atOne]
      | inr u => cases u; simp [vaug, atOne]
    rw [hfun] at hsec
    have hv : S.v (B'.aug p) (vaug k t) =
        S.vol (ProfileEdges.ofPackets (B'.aug p) G) (vaug k t) := rfl
    have hv0 : S.v (B'.aug p) (vaug k 0) =
        S.vol (ProfileEdges.ofPackets (B'.aug p) G) (vaug k 0) := rfl
    have hsec' : S.v (B'.aug p) (vaug k t) -
        S.v (B'.aug p) (vaug k 0) ≤ t * S.v B' k := by
      rw [hv, hv0]
      exact hsec
    linarith [hsec', haug0]
  have hloss : ∀ t : ℝ, S.probeLoss B' k p t =
      t * S.v B' k - S.v (B'.aug p) (vaug k t) := fun _ => rfl
  have hsecant : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      0 ≤ S.v (B'.aug p) (vaug k t) - S.v (B'.aug p) (vaug k s) ∧
      S.v (B'.aug p) (vaug k t) - S.v (B'.aug p) (vaug k s) ≤
        (t - s) * S.v B' k := by
    intro s t hs hst
    have hsec := Sky.Basic.secant (S := S) (hlsc (B'.aug p))
      (vaug k s) (Sum.inr ()) (sub_nonneg.mpr hst)
    have herase' : S.vol ((ProfileEdges.ofPackets (B'.aug p) G).erase
          (Sum.inr ())) (verase (vaug k s) (Sum.inr ())) = S.v B' k := by
      obtain ⟨e, he⟩ : ∃ e : ι ≃ {j : ι ⊕ Unit // j ≠ Sum.inr ()},
          ∀ i, (e i).1 = Sum.inl i :=
        ⟨Equiv.mk (fun i => ⟨Sum.inl i, by simp⟩)
          (fun j => (match hj : j.1 with
            | Sum.inl i => i
            | Sum.inr u => (j.2 (by rw [hj])).elim))
          (fun i => rfl)
          (fun j => by
            obtain ⟨j, hj⟩ := j
            cases j with
            | inl i => rfl
            | inr u => cases u; exact (hj rfl).elim), fun i => rfl⟩
      have hsub : ((ProfileEdges.ofPackets (B'.aug p) G).erase
          (Sum.inr ())).submatrix e = ProfileEdges.ofPackets B' G := by
        have htofun : (((ProfileEdges.ofPackets (B'.aug p) G).erase
            (Sum.inr ())).submatrix e).toFun =
            (ProfileEdges.ofPackets B' G).toFun := by
          funext i j
          show ((B'.aug p) (e i).1 (e j).1).profile G = (B' i j).profile G
          rw [he i, he j]
          rfl
        exact Eq.mp (ProfileEdges.mk.injEq _ _ _ _).symm htofun
      have hfun : (verase (vaug k s) (Sum.inr ())) ∘ e = k := by
        funext i
        show vaug k s (e i).1 = k i
        rw [he i]
        rfl
      have hre := Sky.Basic.reindex (S := S)
        (E := (ProfileEdges.ofPackets (B'.aug p) G).erase (Sum.inr ()))
        (by intro i j
            exact Sky.Basic.regular_lsc (S := S)
              (Sky.Basic.regular_profile (S := S) ((B'.aug p) i.1 j.1)))
        e (verase (vaug k s) (Sum.inr ()))
      rw [hsub, hfun] at hre
      exact hre.symm
    rw [herase'] at hsec
    have hfun : vaug k s + atOne (Sum.inr ()) (t - s) = vaug k t := by
      funext j
      cases j with
      | inl i => simp [vaug, atOne]
      | inr u => cases u; simp [vaug, atOne]
    rw [hfun] at hsec
    have hv : ∀ u : ℝ, S.v (B'.aug p) (vaug k u) =
        S.vol (ProfileEdges.ofPackets (B'.aug p) G) (vaug k u) :=
      fun _ => rfl
    rw [hv, hv]
    exact ⟨hsec.1, hsec.2⟩
  have hmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      S.probeLoss B' k p s ≤ S.probeLoss B' k p t := by
    intro s t hs hst
    have h := (hsecant s t hs hst).2
    rw [hloss, hloss]
    have hexpand : (t - s) * S.v B' k =
        t * S.v B' k - s * S.v B' k := by ring
    linarith [h, hexpand]
  refine ⟨hvnonneg, haugle, ?_, ?_, ?_, hmono, ?_⟩
  · intro t ht
    rw [hloss]
    have h := haugle t ht
    linarith
  · rw [hloss, haug0]
    simp
  · intro t ht
    rw [hloss]
    have h : 0 ≤ S.v (B'.aug p) (vaug k t) :=
      Sky.Basic.nonneg (S := S) _ _
    linarith
  · intro s t hs ht
    rcases le_total s t with hst | hst
    · have h1 := hmono s t hs hst
      have h2 : S.probeLoss B' k p t - S.probeLoss B' k p s ≤
          (t - s) * S.v B' k := by
        rw [hloss, hloss]
        have hnn : 0 ≤ S.v (B'.aug p) (vaug k t) :=
          Sky.Basic.nonneg (S := S) _ _
        have hle := haugle s hs
        have hexpand : (t - s) * S.v B' k =
            t * S.v B' k - s * S.v B' k := by ring
        rw [hexpand]
        have hge := (hsecant s t hs hst).1
        linarith
      have hprod : (0:ℝ) ≤ (t - s) * S.v B' k :=
        mul_nonneg (by linarith) hvnonneg
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s)]
      rw [abs_le]
      constructor <;> linarith
    · have h1 := hmono t s ht hst
      have h2 : S.probeLoss B' k p s - S.probeLoss B' k p t ≤
          (s - t) * S.v B' k := by
        rw [hloss, hloss]
        have hnn : 0 ≤ S.v (B'.aug p) (vaug k s) :=
          Sky.Basic.nonneg (S := S) _ _
        have hle := haugle t ht
        have hexpand : (s - t) * S.v B' k =
            s * S.v B' k - t * S.v B' k := by ring
        rw [hexpand]
        have hge := (hsecant t s ht hst).1
        linarith
      have hprod : (0:ℝ) ≤ (s - t) * S.v B' k :=
        mul_nonneg (by linarith) hvnonneg
      rw [abs_of_nonpos (by linarith : t - s ≤ (0:ℝ))]
      rw [abs_le]
      constructor <;> linarith
