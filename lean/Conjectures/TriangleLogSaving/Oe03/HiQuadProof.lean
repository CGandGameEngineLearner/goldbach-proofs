import Conjectures.TriangleLogSaving.Oe03.HiIncludes
import Conjectures.TriangleLogSaving.Oe03.HiQuad0
import Conjectures.TriangleLogSaving.Oe03.HiQuad1
import Conjectures.TriangleLogSaving.Oe03.HiQuad2
import Conjectures.TriangleLogSaving.Oe03.HiQuad3

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


private lemma step (n k : ℕ) (hf : fourBlock n k = true)
    (ht : ((List.range 175).drop (n+k)).all pairsFrom = true) :
    ((List.range 175).drop n).all pairsFrom = true := by
  let l := (List.range 175).drop n
  have h : (l.take k ++ l.drop k).all pairsFrom = true := by
    rw [List.all_append]
    dsimp only [l]
    unfold fourBlock at hf
    rw [List.drop_drop, hf, ht]
    rfl
  rwa [List.take_append_drop] at h

theorem all_pairs : (List.range 175).all pairsFrom = true := by
  have h : ((List.range 175).drop 0).all pairsFrom = true :=
    step 0 4 four_at0 (
      step 4 5 four_at4 (
      step 9 7 four_at9 (
      step 16 11 four_at16 (
      step 27 2 four_at27 (
      step 29 2 four_at29 (
      step 31 2 four_at31 (
      step 33 2 four_at33 (
      step 35 2 four_at35 (
      step 37 2 four_at37 (
      step 39 2 four_at39 (
      step 41 2 four_at41 (
      step 43 3 four_at43 (
      step 46 3 four_at46 (
      step 49 3 four_at49 (
      step 52 3 four_at52 (
      step 55 4 four_at55 (
      step 59 4 four_at59 (
      step 63 5 four_at63 (
      step 68 6 four_at68 (
      step 74 7 four_at74 (
      step 81 9 four_at81 (
      step 90 14 four_at90 (
      step 104 71 four_at104 (
      (show ((List.range 175).drop 175).all pairsFrom = true by decide +kernel)))))))))))))))))))))))))
  simpa using h

lemma retrieve {n r p t b z : ℕ} (hk : includes n r p = true)
    (hi : inspect n r t b z = true) (ht : t ≤ p)
    (ha : active (z ^^^ (g (p/256) ^^^ g (p % 256))) = true) : b+p ∈ approved := by
  induction n generalizing r with
  | zero => simp [includes] at hk
  | succ n ih =>
    have hp : p ≤ r % 65536 := by
      by_contra! hh
      simp [includes,hh] at hk
    simp only [includes,not_lt.mpr hp,ite_false,Bool.or_eq_true,beq_iff_eq] at hk
    simp only [inspect,not_lt.mpr (ht.trans hp),ite_false,Bool.and_eq_true] at hi
    rcases hk with rfl|hk
    · have he := hi.1
      rw [ha] at he
      simpa using he
    · exact ih hk hi.2

lemma selected {a b d e : ℕ}
    (hab : a < b) (hbd : b < d) (hde : d < e) (he : e < 175)
    (hk : fold ep [a,b,d,e] = 0) (ha : active (fold g [a,b,d,e]) = true) :
    [a,b,d,e] ∈ fours := by
  have hj := List.all_eq_true.mp contains_all d (List.mem_range.mpr (by omega))
  have ht := List.all_eq_true.mp all_pairs a (List.mem_range.mpr (by omega))
  have hf := List.all_eq_true.mp hj e (List.mem_range.mpr he)
  have hp := List.all_eq_true.mp ht b (List.mem_range.mpr (by omega))
  simp only [hde,hab,decide_true,Bool.not_true,Bool.false_or] at hf hp
  have heq : code a ^^^ code b = code d ^^^ code e := by
    simp only [fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] at hk
    rw [code_eq _ (mem_range.mpr (by omega : a < 175)),
        code_eq _ (mem_range.mpr (by omega : b < 175)),
        code_eq _ (mem_range.mpr (by omega : d < 175)),
        code_eq _ (mem_range.mpr he)]
    apply Nat.xor_eq_zero_iff.mp
    rwa [Nat.xor_assoc]
  unfold pair at hp
  rw [heq] at hp
  have hr : ((256*d+e)/256) = d := by omega
  have hs : (256*d+e) % 256 = e := by omega
  have he' : 65536*(256*a+b)+(256*d+e) ∈ approved := by
    apply retrieve hf hp (by omega)
    rw [hr,hs,Nat.xor_assoc]
    simpa only [fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] using ha
  refine List.mem_map.mpr ⟨_,he',?_⟩
  simp only [decode,List.cons.injEq,and_true]
  omega

lemma mem_fours {l : List ℕ} (hl : l.Pairwise (· < ·)) (hr : ∀ i ∈ l, i < 175)
    (hc : l.length = 4) (hk : fold ep l = 0) (ha : active (fold g l) = true) :
    l ∈ fours := by
  rcases l with _|⟨a,_|⟨b,_|⟨d,_|⟨e,l⟩⟩⟩⟩ <;> simp at hc
  subst l
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at hl
  simp at hl hr
  exact selected (by tauto) (by tauto) (by tauto) (by tauto) hk ha

end O3.Hi
