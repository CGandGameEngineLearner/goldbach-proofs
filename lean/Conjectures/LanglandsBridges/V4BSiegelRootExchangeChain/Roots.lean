import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Factor
import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Norm
import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Chars

namespace BR
variable {m : ℕ} {R : Type} [CommRing R]

theorem rootP {i j : Fin m} (hij : i < j) {C B : Masks m} (hc : Reg C) (hb : Reg B)
    (hi : (i,j) ∈ C.1) (he : B = (C.1 \ {(i,j)},C.2)) :
    rootFactor B C (P (R:=R) i j) (groupX _ (Psq i j)) := by
  have he' : (i,j) ∉ B.1 := by rw [he];simp
  refine factor hc (Psq i j) ?_ ?_ ?_ psiP (sepP hb hij he') (normP hij hc hi he)
  · rintro x ⟨a,b,s,hab,h⟩
    refine ⟨a,b,s,hab,?_⟩
    rw [he] at h
    rcases h with h|⟨h,h'⟩|⟨h,h'⟩
    · exact .inl h
    · exact .inr (.inl ⟨h.1,h'⟩)
    · exact .inr (.inr ⟨h,h'⟩)
  · rintro x ⟨a,b,s,hab,h⟩
    rw [he]
    rcases h with h|⟨h,h'⟩|⟨h,h'⟩
    · exact .inl ⟨a,b,s,hab,.inl h⟩
    · by_cases e : (a,b) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact .inr ⟨s,h'⟩
      · exact .inl ⟨a,b,s,hab,.inr (.inl ⟨⟨h,e⟩,h'⟩)⟩
    · exact .inl ⟨a,b,s,hab,.inr (.inr ⟨h,h'⟩)⟩
  · exact fun s x hx => ⟨i,j,s,hij,.inr (.inl ⟨hi,hx⟩)⟩

theorem rootN {i j : Fin m} (hij : i < j) {C B : Masks m} (hc : Reg C) (hb : Reg B)
    (hi : (i,j) ∈ C.2) (he : B = (C.1,C.2 \ {(i,j)})) :
    rootFactor B C (N (R:=R) i j) (groupX _ (Nsq i j)) := by
  have he' : (i,j) ∉ B.2 := by rw [he];simp
  refine factor hc (Nsq i j) ?_ ?_ ?_ psiN (sepN hb hij he') (normN hij hc hi he)
  · rintro x ⟨a,b,s,hab,h⟩
    refine ⟨a,b,s,hab,?_⟩
    rw [he] at h
    rcases h with h|⟨h,h'⟩|⟨h,h'⟩
    · exact .inl h
    · exact .inr (.inl ⟨h,h'⟩)
    · exact .inr (.inr ⟨h.1,h'⟩)
  · rintro x ⟨a,b,s,hab,h⟩
    rw [he]
    rcases h with h|⟨h,h'⟩|⟨h,h'⟩
    · exact .inl ⟨a,b,s,hab,.inl h⟩
    · exact .inl ⟨a,b,s,hab,.inr (.inl ⟨h,h'⟩)⟩
    · by_cases e : (a,b) = (i,j)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact .inr ⟨s,h'⟩
      · exact .inl ⟨a,b,s,hab,.inr (.inr ⟨⟨h,e⟩,h'⟩)⟩

  · exact fun s x hx => ⟨i,j,s,hij,.inr (.inr ⟨hi,hx⟩)⟩

theorem combine (C D : Masks m) (i j k : Fin m) (hij : i < j) (hi : (i,j) ∈ C.1)
    (B : Masks m) (hb : B = (C.1 \ {(i,j)}, C.2))
    (he : D = B ∨ (i.val + 1 = k.val ∧ k < j ∧ (k,j) ∉ C.2 ∧ D = (B.1, insert (k,j) B.2)))
    (hC : Reg C) (hB : Reg B) (hD : Reg D) :
    additive R C ∧ additive R B ∧ additive R D ∧
    ∃ x : R → G m R, rootFactor B C (P i j) x ∧
      (D ≠ B → ∃ y : R → G m R, rootFactor B D (N k j) y ∧
        ∀ s t, let h := x s * y t * (x s)⁻¹ * (y t)⁻¹
               h ∈ H B ∧ h.val = 1 + (s*t) • A i k ∧ ψ h = s*t) := by
  refine ⟨addH hC,addH hB,addH hD,_,rootP hij hC hB hi hb,?_⟩
  intro ne
  obtain ⟨hik,hkj,hn,hd⟩ := he.resolve_left ne
  have hmem : (k,j) ∈ D.2 := by rw [hd]; simp
  have heq : B = (D.1,D.2 \ {(k,j)}) := by
    have h : (k,j) ∉ B.2 := by rw [hb];exact hn
    rw [hd]
    apply Prod.ext
    · rfl
    · change B.2 = insert (k,j) B.2 \ {(k,j)}
      ext p
      by_cases ep : p = (k,j)
      · subst p; simp [h]
      · simp [ep]
  refine ⟨_,rootN hkj hD hB hmem heq,?_⟩
  intro s t
  let x := groupX (P (R:=R) i j) (Psq _ _)
  let y := groupX (N (R:=R) k j) (Nsq _ _)
  have hne : (i,j) ≠ (k,j) := fun h => by have e := (Prod.mk.inj h).1;omega
  have h := PN i j k j hij hkj hne s t (x s) (y t) rfl rfl
  rw [if_pos rfl] at h
  exact ⟨Subgroup.subset_closure (show gen B _ from ⟨i,k,s*t,by omega,.inl h⟩),
    h,psiA hik _ _ h⟩
end BR