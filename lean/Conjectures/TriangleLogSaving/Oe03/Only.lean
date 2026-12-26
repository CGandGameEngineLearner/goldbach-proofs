import Conjectures.TriangleLogSaving.Oe02.Key
import Conjectures.TriangleLogSaving.Oe02.NoFive
import Conjectures.TriangleLogSaving.Oe02.Price
import Conjectures.TriangleLogSaving.Oe03.Search

namespace O3
open OE JG13KPrime

/-! Split a six-row set into its first and last triples. The key
condition specifies one page, and every necessary slot of that page
was inspected by the front test. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma only_six
    (hfront : ∀ i j, i < j → j < 171 → mid i j = true)
    (hrear : ∀ a, 3 ≤ a → a < 173 → rear a = true)
    (l : List ℕ) (hs : l.Pairwise (· < ·)) (hb : ∀ i ∈ l, i < 175) (hl : l.length ≤ 6)
    (hk : fold key l = 10) (hp : priceOK (fold price l) = true) :
    l = [21,22,44,96,102,122] ∨ l = [30,37,47,103,121,173] := by
  have h6 : l.length = 6 := by
    by_contra hn
    have h := impossible hs hb (by omega) hk
    rw [hp] at h
    exact Bool.noConfusion h
  rcases l with _|⟨i,_|⟨j,_|⟨k,_|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at h6 <;> try omega
  simp [List.pairwise_cons] at hs hb
  have hx := hfront i j (by omega) (by omega)
  have hy := hrear a (by omega) (by omega)
  unfold mid at hx
  unfold rear at hy
  have ht := (rangeSliceAll_eq_true_iff _ _ _).mp hx k (by omega) (by omega)
  have hb' := (rangeSliceAll_eq_true_iff _ _ _).mp hy b (by omega) (by omega)
  have hr := (rangeSliceAll_eq_true_iff _ _ _).mp hb' c (by omega) (by omega)
  have he : 10 ^^^ eval3 key i j k = eval3 key a b c := by
    have h : eval3 key i j k ^^^ eval3 key a b c = 10 := by
      simpa only [eval3,fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero,Nat.xor_assoc] using hk
    rw [Nat.xor_comm 10,← h,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  unfold examine at ht
  rw [he] at ht
  unfold locate3 at hr
  have hw := permitted (v := eval3 price i j k) (f := enc i j k) (t := (k+1)*65536)
     hr (by unfold enc; omega) ht
  have hp' : priceOK (eval3 price i j k ^^^ cost (enc a b c)) = true := by
    rw [cost,show enc a b c/65536=a by unfold enc;omega,
      show (enc a b c/256) % 256=b by unfold enc;omega, show enc a b c % 256 = c by unfold enc;omega]
    simpa only [eval3,fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero,Nat.xor_assoc] using hp
  rw [pricePass,hp'] at hw
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,enc] at hw
  simp only [List.cons.injEq,and_true]
  omega
end O3
