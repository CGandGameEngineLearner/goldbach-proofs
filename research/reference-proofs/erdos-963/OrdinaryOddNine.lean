import Erdos963OrdinarySeven
import Erdos963ParityLift

/-! Plasma's nine-odd-elements argument, from the Erdős 963 proof sketch. -/

open Erdos963SixtyFour
namespace Erdos963OrdinarySmall

private theorem no_room {n : ℕ} (x : Fin (n+1) → ℤ) (y : Fin n → ℤ)
    (hx : Function.Injective x) (cover : ∀ i, ∃ j, x i=y j) : False := by
  classical
  choose f hf using cover
  have hfi : Function.Injective f := by
    intro i j he
    apply hx
    rw [hf i,hf j,he]
  have hh := Fintype.card_le_of_injective f hfi
  simp at hh

private theorem covered {A : Finset ℤ} (hf : ¬HasSubset A 5)
    (hA : ∀ z ∈ A, 0<z ∧ ¬(2:ℤ)∣z) {x a b c d : ℤ}
    (ix : x∈A) (ia : a∈A) (ib : b∈A) (ic : c∈A) (id' : d∈A)
    (hxa : x<a) (hab : a<b) (hbc : b<c) (hcd : c<d) :
    Clash a b c d ∨ x=|a+b-c| ∨ x=|a+b-d| ∨ x=|a+c-d| ∨ x=|b+c-d| := by
  by_contra no
  simp only [not_or] at no
  apply hf
  apply extract (v:=![x,a,b,c,d])
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · have avoid {u v w : ℤ} (h : x ≠ |u+v-w|) : ¬Clash x u v w := by
      have px := (hA x ix).1
      intro hc
      rcases hc with he | he
      · apply h
        rw [abs_of_nonneg (by omega)]
        omega
      · apply h
        rw [abs_of_nonpos (by omega)]
        omega
    exact odd_five_clear (hA x ix).1 hxa hab hbc hcd (hA x ix).2 (hA a ia).2
      (hA b ib).2 (hA c ic).2 (hA d id').2
      (avoid no.2.1) (avoid no.2.2.1) (avoid no.2.2.2.1) (avoid no.2.2.2.2) no.1

theorem nine_odd (A : Finset ℤ) (hA : ∀ z ∈ A, 0<z ∧ ¬(2:ℤ)∣z) (hn : 8<A.card) :
    HasSubset A 5 := by
  classical
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (show 9 ≤ A.card by omega)
  let z : Fin 9 → ℤ := S.orderEmbOfFin hs
  have hz : StrictMono z := (S.orderEmbOfFin hs).strictMono
  have mem (i : Fin 9) : z i∈A := hS (S.orderEmbOfFin_mem hs i)
  by_contra hf
  have cover {i a b c d : Fin 9} (h1 : i<a) (h2 : a<b) (h3 : b<c) (h4 : c<d) :=
    covered hf hA (mem i) (mem a) (mem b) (mem c) (mem d) (hz h1) (hz h2) (hz h3) (hz h4)
  let low {n : ℕ} (hn : n≤9) (i : Fin n) : ℤ := z (Fin.castLE hn i)
  have low_inj {n : ℕ} (hn : n≤9) : Function.Injective (low hn) := by
    intro i j he
    exact Fin.ext (congrArg (fun k : Fin 9 => k.val) (hz.injective he))
  have top : Clash (z 5) (z 6) (z 7) (z 8) := by
    by_contra htop
    apply no_room (n:=4) (low (by decide)) ![|z 5+z 6-z 7|,|z 5+z 6-z 8|,
      |z 5+z 7-z 8|,|z 6+z 7-z 8|] (low_inj _)
    intro i
    let j : Fin 9 := Fin.castLE (by decide) i
    have hj : j<5 := by change i.val<5; omega
    rcases cover hj (by decide : (5:Fin 9)<6) (by decide : (6:Fin 9)<7)
        (by decide : (7:Fin 9)<8) with h | h | h | h | h
    · exact (htop h).elim
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  have ha0 := (hA _ (mem 4)).1
  have hua := hz (by decide : (4:Fin 9)<5)
  have different : ¬Clash (z 4) (z 6) (z 7) (z 8) := by
    unfold Clash at *
    omega
  have removed : |z 6+z 7-z 8|=z 5 := by
    rcases top with h | h
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  apply no_room (n:=3) (low (by decide)) ![|z 4+z 6-z 7|,|z 4+z 6-z 8|,|z 4+z 7-z 8|]
    (low_inj _)
  intro i
  let j : Fin 9 := Fin.castLE (by decide) i
  have hj : j<4 := by change i.val<4; omega
  rcases cover hj (by decide : (4:Fin 9)<6) (by decide : (6:Fin 9)<7)
      (by decide : (7:Fin 9)<8) with h | h | h | h | h
  · exact (different h).elim
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · have hja := hz hj
    rw [removed] at h
    omega

theorem fifteen_positive (A : Finset ℤ) (pos : ∀ x ∈ A, 0<x) (big : 14<A.card) :
    HasSubset A 5 :=
  Erdos963ParityLift.positive_bound (u:=6) (v:=8) seven_positive nine_odd A pos big

#print axioms nine_odd
#print axioms fifteen_positive

end Erdos963OrdinarySmall
