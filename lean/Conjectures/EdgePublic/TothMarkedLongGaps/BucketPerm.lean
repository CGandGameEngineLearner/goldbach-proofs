import Conjectures.EdgePublic.TothMarkedLongGaps.Bucket

namespace Mark783
open Equiv
open scoped Classical
noncomputable section

variable {m k : ℕ}

lemma totalBuckets {ι : Type} [Fintype ι] (c : ι → Fin (m+1)) :
    (∑ i : Fin m, BLen c i) + N c = Fintype.card ι := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv c)
  rw [Fintype.card_sigma, Fin.sum_univ_castSucc] at h
  exact h

lemma cardU (start : Fin m → Fin k) (hs : Function.Injective start) :
    m + Fintype.card (U start) = k := by
  have hr : Fintype.card {x : Fin k // x ∈ Set.range start} = m :=
    (Fintype.card_congr (Equiv.ofInjective start hs)).symm.trans (Fintype.card_fin m)
  have h := Fintype.card_le_of_injective start hs
  simp only [Fintype.card_fin] at h
  unfold U
  rw [Fintype.card_subtype_compl (fun x => x ∈ Set.range start),hr,Fintype.card_fin]
  omega

private abbrev BIndex {ι : Type} [Fintype ι] (c : ι → Fin (m+1)) :=
  (Σ i : Fin m, Fin (BLen c i + 1)) ⊕ Fin (N c)

variable (start stop : Fin m → Fin k) (hs : Function.Injective start)
    (ht : Function.Injective stop) (hr : Set.range start = Set.range stop)
    (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c)))

private lemma indexCard (h : Function.Injective start) :
    Fintype.card (BIndex c) = Fintype.card (Fin k) := by
  simp only [BIndex, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have h1 := cardU start h
  have h2 := totalBuckets c
  omega

private def src : BIndex c → Fin k
  | .inl ⟨i,j⟩ => Fin.cases (motive := fun _ => Fin k) (start i) (fun l => (o i l).val.val) j
  | .inr j => (tailEq c j).val.val

private def tgt : BIndex c → Fin k
  | .inl ⟨i,j⟩ => Fin.lastCases (motive := fun _ => Fin k) (stop (γ i))
      (fun l => (o i l).val.val) j
  | .inr j => (tailEq c (ρ j)).val.val

lemma bucketCases (x : U start) :
    (∃ i : Fin m, ∃ j : Fin (BLen c i), (o i j).val = x) ∨
    (∃ j : Fin (N c), (tailEq c j).val = x) := by
  have aux (a : Fin (m+1)) (h : c x = a) :
      (∃ i : Fin m, ∃ j : Fin (BLen c i), (o i j).val = x) ∨
      (∃ j : Fin (N c), (tailEq c j).val = x) := by
    induction a using Fin.lastCases with
    | last =>
      obtain ⟨j,hj⟩ := (tailEq c).surjective ⟨x,h⟩
      exact Or.inr ⟨j,congrArg Subtype.val hj⟩
    | cast i =>
      obtain ⟨j,hj⟩ := (o i).surjective ⟨x,h⟩
      exact Or.inl ⟨i,j,congrArg Subtype.val hj⟩
  exact aux (c x) rfl

private lemma srcBij (h : Function.Injective start) :
    Function.Bijective (src start c o) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,indexCard start c h⟩
  intro x
  by_cases h : x ∈ Set.range start
  · obtain ⟨i,rfl⟩ := h
    exact ⟨.inl ⟨i,0⟩,by simp [src]⟩
  rcases bucketCases start c o ⟨x,h⟩ with ⟨i,j,hj⟩|⟨j,hj⟩
  · exact ⟨.inl ⟨i,j.succ⟩,by simp [src,hj]⟩
  exact ⟨.inr j,by simp [src,hj]⟩

private lemma tgtBij (h : Function.Injective start) (he : Set.range start = Set.range stop) :
    Function.Bijective (tgt start stop c γ o ρ) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,indexCard start c h⟩
  intro x
  by_cases h : x ∈ Set.range start
  · rw [he] at h
    obtain ⟨i,rfl⟩ := h
    exact ⟨.inl ⟨γ⁻¹ i,Fin.last _⟩,by simp [tgt]⟩
  rcases bucketCases start c o ⟨x,h⟩ with ⟨i,j,hj⟩|⟨j,hj⟩
  · exact ⟨.inl ⟨i,j.castSucc⟩,by simp [tgt,hj]⟩
  exact ⟨.inr (ρ⁻¹ j),by simp [tgt,hj]⟩

def encode (start stop : Fin m → Fin k)
    (hs : Function.Injective start) (_ht : Function.Injective stop)
    (hr : Set.range start = Set.range stop) (c : U start → Fin (m+1))
    (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c))) : Perm (Fin k) :=
  (ofBijective _ (srcBij start c o hs)).symm.trans
    (ofBijective _ (tgtBij start stop c γ o ρ hs hr))

private lemma enc (p : BIndex c) :
    encode start stop hs ht hr c γ o ρ (src start c o p) = tgt start stop c γ o ρ p := by
  let e := ofBijective _ (srcBij start c o hs)
  change tgt start stop c γ o ρ (e.symm (e p)) = _
  rw [e.symm_apply_apply]

theorem encode_tail (j : Fin (N c)) :
    encode start stop hs ht hr c γ o ρ (tailEq c j).val.val = (tailEq c (ρ j)).val.val :=
  enc start stop hs ht hr c γ o ρ (.inr j)

private lemma encPre (i : Fin m) (j : Fin (BLen c i + 1)) :
    (encode start stop hs ht hr c γ o ρ : Fin k → Fin k)^[j.val] (start i) =
      src start c o (.inl ⟨i,j⟩) := by
  induction j using Fin.induction with
  | zero => simp [src]
  | succ j ih =>
    rw [Fin.val_succ, Function.iterate_succ_apply', ← Fin.val_castSucc j, ih,
      enc start stop hs ht hr c γ o ρ]
    simp [src,tgt]

theorem encode_hit (i : Fin m) :
    ((encode start stop hs ht hr c γ o ρ : Fin k → Fin k)^[BLen c i + 1]) (start i) = stop (γ i) := by
  rw [Function.iterate_succ_apply',← Fin.val_last (BLen c i),encPre start stop hs ht hr c γ o ρ,
    enc start stop hs ht hr c γ o ρ]
  simp [tgt]

theorem encode_in (i : Fin m) (j : Fin (BLen c i)) :
    ((encode start stop hs ht hr c γ o ρ : Fin k → Fin k)^[j.val + 1]) (start i) = (o i j).val.val := by
  simpa [src] using encPre start stop hs ht hr c γ o ρ i j.succ

end
end Mark783
