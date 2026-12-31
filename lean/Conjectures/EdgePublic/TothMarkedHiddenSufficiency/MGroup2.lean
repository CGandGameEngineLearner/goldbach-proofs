import Mathlib
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup0

namespace Mark783
open Equiv
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {m k : ℕ}

abbrev A (c : ι → Fin (m+1)) (j : Fin (m+1)) := {x : ι // c x = j}

def N (c : ι → Fin (m+1)) := Fintype.card (A c (Fin.last m))

def BLen (c : ι → Fin (m+1)) (i : Fin m) := Fintype.card (A c i.castSucc)

abbrev BOrd (c : ι → Fin (m+1)) :=
  ∀ i : Fin m, Fin (BLen c i) ≃ A c i.castSucc

abbrev BData (ι : Type) [Fintype ι] (m : ℕ) :=
  Σ c : ι → Fin (m+1), Perm (Fin m) × BOrd c × Perm (Fin (N c))

def tailEq (c : ι → Fin (m+1)) : Fin (N c) ≃ A c (Fin.last m) :=
  (Fintype.equivFin _).symm

abbrev U (start : Fin m → Fin k) := {x : Fin k // x ∉ Set.range start}

end
end Mark783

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

namespace Mark783
open Equiv
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open scoped Classical
noncomputable section

variable {m k : ℕ} (start stop : Fin m → Fin k) (hs : Function.Injective start)
    (ht : Function.Injective stop) (hr : Set.range start = Set.range stop)
    (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c)))
    (c' : U start → Fin (m+1)) (γ' : Perm (Fin m)) (o' : BOrd c') (ρ' : Perm (Fin (N c')))

private theorem len_le_of_encode_eq
    (he : encode start stop hs ht hr c γ o ρ = encode start stop hs ht hr c' γ' o' ρ')
    (i : Fin m) : BLen c i ≤ BLen c' i := by
  by_contra! h
  let j : Fin (BLen c i) := ⟨BLen c' i,h⟩
  have H := encode_in start stop hs ht hr c γ o ρ i j
  rw [he] at H
  have H' := encode_hit start stop hs ht hr c' γ' o' ρ' i
  have hv : (o i j).val.val = stop (γ' i) := H.symm.trans H'
  apply (o i j).val.property
  rw [hv]
  apply hr.symm.subset
  exact Set.mem_range_self _

private theorem color_of_encode_eq
    (he : encode start stop hs ht hr c γ o ρ = encode start stop hs ht hr c' γ' o' ρ')
    (x : U start) (i : Fin m) (hi : c x = i.castSucc) :
    c' x = i.castSucc := by
  obtain ⟨j,hj⟩ := (o i).surjective ⟨x,hi⟩
  let l : Fin (BLen c' i) := ⟨j.val,j.isLt.trans_le
    (len_le_of_encode_eq start stop hs ht hr c γ o ρ c' γ' o' ρ' he i)⟩
  have H := encode_in start stop hs ht hr c γ o ρ i j
  rw [he,hj] at H
  have H' := encode_in start stop hs ht hr c' γ' o' ρ' i l
  have h : x = (o' i l).val := Subtype.ext (H.symm.trans H')
  rw [h]
  exact (o' i l).property

theorem encode_injective :
    Function.Injective (fun d : BData (U start) m =>
      encode start stop hs ht hr d.1 d.2.1 d.2.2.1 d.2.2.2) := by
  rintro ⟨c,γ,o,ρ⟩ ⟨c',γ',o',ρ'⟩ he
  change encode start stop hs ht hr c γ o ρ = encode start stop hs ht hr c' γ' o' ρ' at he
  have hc : c = c' := by
    funext x
    have h (i : Fin m) : c x = i.castSucc ↔ c' x = i.castSucc :=
      ⟨color_of_encode_eq start stop hs ht hr c γ o ρ c' γ' o' ρ' he x i,
        color_of_encode_eq start stop hs ht hr c' γ' o' ρ' c γ o ρ he.symm x i⟩
    rcases Fin.eq_castSucc_or_eq_last (c x) with ⟨i,hi⟩|hi
    · exact hi.trans ((h i).mp hi).symm
    rcases Fin.eq_castSucc_or_eq_last (c' x) with ⟨i,hj⟩|hj
    · exact ((h i).mpr hj).trans hj.symm
    exact hi.trans hj.symm
  subst c'
  have hg : γ = γ' := by
    apply Equiv.ext
    intro i
    apply ht
    rw [← encode_hit start stop hs ht hr c γ o ρ i, he,
      encode_hit start stop hs ht hr c γ' o' ρ' i]
  have ho : o = o' := by
    funext i
    apply Equiv.ext
    intro j
    apply Subtype.ext
    apply Subtype.ext
    rw [← encode_in start stop hs ht hr c γ o ρ i j, he,
      encode_in start stop hs ht hr c γ' o' ρ' i j]
  have hρ : ρ = ρ' := by
    apply Equiv.ext
    intro j
    apply (tailEq c).injective
    apply Subtype.ext
    apply Subtype.ext
    rw [← encode_tail start stop hs ht hr c γ o ρ j,he,
      encode_tail start stop hs ht hr c γ' o' ρ' j]
  subst γ'; subst o'; subst ρ'
  rfl

theorem sum_encode
    (hcard : Fintype.card (BData (U start) m) = (m + Fintype.card (U start)).factorial)
    (F : Perm (Fin k) → ℝ) :
    (∑ π, F π) = ∑ c : U start → Fin (m+1), ∑ γ : Perm (Fin m), ∑ o : BOrd c,
      ∑ ρ : Perm (Fin (N c)), F (encode start stop hs ht hr c γ o ρ) := by
  let e (d : BData (U start) m) :=
    encode start stop hs ht hr d.1 d.2.1 d.2.2.1 d.2.2.2
  have H : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨encode_injective start stop hs ht hr, ?_⟩
    rw [hcard,cardU start hs,Fintype.card_perm,Fintype.card_fin]
  rw [← Equiv.sum_comp (Equiv.ofBijective e H) F]
  simp only [BData,Fintype.sum_sigma,Fintype.sum_prod_type,Equiv.ofBijective_apply,e]

theorem unif_encode
    (hcard : Fintype.card (BData (U start) m) = (m + Fintype.card (U start)).factorial)
    (F : Perm (Fin k) → ℝ) :
    unifK k F = (1 / ((m + Fintype.card (U start)).factorial : ℝ)) *
      ∑ c : U start → Fin (m+1), ∑ γ : Perm (Fin m), ∑ o : BOrd c,
        ∑ ρ : Perm (Fin (N c)), F (encode start stop hs ht hr c γ o ρ) := by
  rw [unifK, sum_encode start stop hs ht hr hcard F, cardU start hs]

end
end Mark783

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset

variable {m k : ℕ} {start : Fin m → Fin k}

def tailMap (c : U start → Fin (m+1)) (i : Fin (N c)) : Fin k :=
  (tailEq c i).val.val

lemma tailMap_inj (c : U start → Fin (m+1)) : Function.Injective (tailMap c) := by
  intro a b h
  exact (tailEq c).injective (Subtype.ext (Subtype.ext h))

lemma tailMap_ne (c : U start → Fin (m+1)) (i : Fin (N c)) (j : Fin m) :
    tailMap c i ≠ start j := fun h => (tailEq c i).val.property ⟨j,h.symm⟩

lemma tailSum {ι : Type} [Fintype ι] (c : ι → Fin (m+1)) (w : ι → ℝ) :
    ∑ i : Fin (N c), w (tailEq c i).val = bucket w c (Fin.last m) := by
  change (∑ i : Fin (N c), (fun x : A c (Fin.last m) => w x.val) (tailEq c i)) = _
  rw [Equiv.sum_comp (tailEq c) (fun x : A c (Fin.last m) => w x.val), bucket]
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

variable (start stop : Fin m → Fin k) (hs : Function.Injective start)
    (ht : Function.Injective stop) (hr : Set.range start = Set.range stop)
    (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c)))

theorem orbit_tail (i : Fin (N c)) :
    orbitOf (encode start stop hs ht hr c γ o ρ) (tailMap c i) =
      (orbitOf ρ i).image (tailMap c) := by
  let π := encode start stop hs ht hr c γ o ρ
  have h (n : ℕ) : (π : Fin k → Fin k)^[n] (tailMap c i) =
      tailMap c ((ρ : Fin (N c) → Fin (N c))^[n] i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact encode_tail start stop hs ht hr c γ o ρ _
  ext y
  rw [mem_orbitOf,sameCycle_iff_exists_nat_iterate,mem_image]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨_,mem_orbitOf.mpr (sameCycle_iff_exists_nat_iterate.mpr ⟨n,rfl⟩),(h n).symm⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨n,rfl⟩ := sameCycle_iff_exists_nat_iterate.mp (mem_orbitOf.mp hj)
  exact ⟨n,h n⟩

theorem free_orbit_tail (x : Fin k)
    (hx : ∀ i : Fin m, start i ∉ orbitOf (encode start stop hs ht hr c γ o ρ) x) :
    ∃ j, tailMap c j = x := by
  let π := encode start stop hs ht hr c γ o ρ
  have h : x ∉ Set.range start := by
    rintro ⟨i,rfl⟩
    exact hx i (self_mem_orbitOf _ _)
  rcases bucketCases start c o ⟨x,h⟩ with ⟨i,j,hj⟩|⟨j,hj⟩
  · exfalso
    exact hx i (mem_orbitOf.mpr (Equiv.Perm.SameCycle.symm
      (sameCycle_iff_exists_nat_iterate.mpr ⟨j.val+1,
        (encode_in start stop hs ht hr c γ o ρ i j).trans (congrArg Subtype.val hj)⟩)))
  exact ⟨j,congrArg Subtype.val hj⟩

end
end Mark783
