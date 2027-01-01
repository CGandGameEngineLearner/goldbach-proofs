import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.FormPlace
import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.FormRemove
import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Fixed
import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Full
import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Stable
import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Count
import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Extend
import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Compare

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] (n : ℕ),
    let I := Fin (2*n+1)
    let orth := fun {L : Type} [Fintype L] (B : Matrix L L k) (r : Γ → Matrix L L k) =>
      {A : Matrix L L k | A.transpose * B * A = B ∧ ∀ g, Commute A (r g)}
    let special := fun {L : Type} [Fintype L] [DecidableEq L]
      (B : Matrix L L k) (r : Γ → Matrix L L k) => {A ∈ orth B r | A.det = 1}
    let fixed := fun {L : Type} [Fintype L] (r : Γ → Matrix L L k) (x : L → k) =>
      ∀ g, (r g).mulVec x = x
    let ss := fun {L : Type} [Fintype L] (r : Γ → Matrix L L k) =>
      let stable := fun U : Submodule k (L → k) => ∀ g, ∀ x ∈ U, (r g).mulVec x ∈ U
      ∀ U, stable U → ∃ W, stable W ∧ IsCompl U W
    let add := fun {L : Type} (A : Matrix L L k) =>
      Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) k)
    let addsLine := fun {L J : Type} [Fintype L] [Fintype J] [DecidableEq L] [DecidableEq J]
      (B : Matrix L L k) (r : Γ → Matrix L L k) (D : Matrix J J k) (s : Γ → Matrix J J k) =>
      ∃ (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k),
        T * U = 1 ∧ U * T = 1 ∧ T.transpose * D * T = add B ∧
        (∀ g, s g * T = T * add (r g)) ∧
        (∀ x, fixed r x → x = 0) ∧
        (∀ x, fixed s x ↔ ∃ c : k, x = c • T.col (Sum.inr 0)) ∧
        (orth D s).ncard = 2 * (orth B r).ncard ∧
        ∀ g, (s g).charpoly = (r g).charpoly * (Polynomial.X - 1)
    ∀ (B : Matrix I I k) (ρ : Γ →* (Matrix I I k)ˣ),
    let r := fun g => (ρ g).val
    2 ≤ n → IsUnit B → B.transpose = B → ss r →
    (∀ g, (r g).transpose * B * r g = B ∧ (r g).det = 1) →
    (special B r).Finite →
    let hasLine := ∃ x, x ≠ 0 ∧ fixed r x
    let m := if hasLine then n else n+1
    let J := Fin (2*m)
    (orth B r).Finite ∧ 4 ≤ 2*m ∧
    ∀ D : Matrix J J k, IsUnit D → D.transpose = D →
      ∃ σ : Γ →* (Matrix J J k)ˣ,
        let s := fun g => (σ g).val
        ss s ∧ (∀ g, (s g).transpose * D * s g = D ∧ (s g).det = 1) ∧
        (orth D s).Finite ∧ (special D s).Finite ∧ σ.ker = ρ.ker ∧
        (hasLine → addsLine D s B r) ∧ (¬ hasLine → addsLine B r D s)) := by
  classical
  intro k Γ _ _ _ _ n I orth special fixed ss add addsLine B ρ r hn hB hb hs hp hf hasLine m J
  have fo := OL.full n B r hB hf
  refine ⟨fo, ?_, ?_⟩
  · unfold m
    split <;> omega
  intro D hD hd
  by_cases h : hasLine
  · have hm : m = n := if_pos h
    have hc : Fintype.card (J ⊕ Fin 1) = Fintype.card I := by
      simp only [Fintype.card_sum, I, J, Fintype.card_fin, hm]
    obtain ⟨x,hx,hq,huniq⟩ := OL.line B ρ hB hb hs hp fo h
    obtain ⟨T,U,htu,hut,he,hcol⟩ := OL.place (OL.add D) B hc (OL.addUnit D hD)
      (OL.addSymm D hd) hB hb (Sum.inr 0) (by simp [OL.add]) x hq
    obtain ⟨σ,hi⟩ := OL.remove D B ρ hD hp T U htu hut he (by rw [hcol]; exact hx)
    have hbig : ∀ y, OL.fixed (OL.mat ρ) y ↔ ∃ c : k, y = c • T.col (Sum.inr 0) := by
      rw [hcol]
      intro y
      refine ⟨huniq y, ?_⟩
      rintro ⟨c,rfl⟩ g
      rw [Matrix.mulVec_smul, hx g]
    have hz := (OL.fixed_iff (OL.mat σ) r T U htu hut hi).mpr hbig
    obtain ⟨hpres,hpoly⟩ := OL.compareRep D B (OL.mat σ) r hc T U htu hut he hi
    have hp' := hpres.mpr hp
    obtain ⟨fin,card⟩ := OL.count D B σ r hD hd hp' hz T U htu hut he hi
    have ff := fin.mp fo
    refine ⟨σ, (OL.stable (OL.mat σ) r T U htu hut hi).mpr hs, hp', ff,
      ff.subset (fun _ ha => ha.1), (OL.kernels σ ρ T U htu hut hi).symm, ?_, ?_⟩
    · exact fun _ => ⟨T,U,htu,hut,he,hi,hz,hbig,card ff,hpoly⟩
    · exact fun h' => (h' h).elim
  · have hm : m = n+1 := if_neg h
    have hc : Fintype.card (I ⊕ Fin 1) = Fintype.card J := by
      simp only [Fintype.card_sum, I, J, Fintype.card_fin, hm]
      omega
    obtain ⟨T,U,htu,hut,he⟩ := OL.iso (OL.add B) D hc (OL.addUnit B hB)
      (OL.addSymm B hb) hD hd
    obtain ⟨σ,hi⟩ := OL.extend ρ T U htu hut
    have hz : ∀ x, OL.fixed r x → x = 0 := fun x hx =>
      Classical.byContradiction fun hn' => h ⟨x,hn',hx⟩
    have hbig := (OL.fixed_iff r (OL.mat σ) T U htu hut hi).mp hz
    obtain ⟨hpres,hpoly⟩ := OL.compareRep B D r (OL.mat σ) hc T U htu hut he hi
    obtain ⟨fin,card⟩ := OL.count B D ρ (OL.mat σ) hB hb hp hz T U htu hut he hi
    have ff := fin.mpr fo
    refine ⟨σ, (OL.stable r (OL.mat σ) T U htu hut hi).mp hs, hpres.mp hp, ff,
      ff.subset (fun _ ha => ha.1), OL.kernels ρ σ T U htu hut hi, ?_, ?_⟩
    · exact fun h' => (h h').elim
    · exact fun _ => ⟨T,U,htu,hut,he,hi,hz,hbig,card fo,hpoly⟩
