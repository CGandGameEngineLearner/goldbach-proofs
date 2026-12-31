import Conjectures.EdgePublic.TothMarkedLongGaps.BucketPerm
import Conjectures.EdgePublic.TothMarkedLongGaps.Base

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
