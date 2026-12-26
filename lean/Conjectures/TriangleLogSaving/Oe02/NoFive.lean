import Conjectures.TriangleLogSaving.Oe02.AllRanks
import Conjectures.TriangleLogSaving.Oe02.RankPairs

/-! Completeness of the table lookup for the rank-one obstruction. -/
namespace OE
open JG13KPrime

private lemma extract {n w p t v : ℕ} (f : found n w p = true) (h : passes n w t v = true)
    (ht : t ≤ p) :
    priceOK (v ^^^ (price (p/256) ^^^ price (p % 256))) = false := by
  induction n generalizing w with
  | zero => simp [found] at f
  | succ n ih =>
    have hp : p ≤ w % 65536 := by
      by_contra! hh
      simp [found,hh] at f
    simp only [found,not_lt.mpr hp,ite_false,Bool.or_eq_true,beq_iff_eq] at f
    simp only [passes,not_lt.mpr (ht.trans hp),ite_false,Bool.and_eq_true,Bool.not_eq_true'] at h
    rcases f with rfl|f
    · exact h.1
    · exact ih f h.2

private lemma pair_complete {a b : ℕ} (hab : min 175 (a+1) ≤ b) (ha : a ≤ 175) (hb : b ≤ 175) :
    found 11 (bucket (key a ^^^ key b)) (256*a+b) = true := by
  have h := (rangeAll_eq_true_iff _ _).mp pairs_ok a (by omega)
  unfold checkPair at h
  exact (rangeSliceAll_eq_true_iff _ _ _).mp h b hab (by omega)

private lemma tested {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ 175) :
    triple i j k = true := by
  have h := check_all i (by omega)
  unfold checkFirst at h
  have h' := (rangeSliceAll_eq_true_iff _ _ _).mp h j hij (by omega)
  exact (rangeSliceAll_eq_true_iff _ _ _).mp h' k hjk (by omega)

private lemma solve_pair {i j k a b : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hka : k ≤ a)
    (hab : min 175 (a+1) ≤ b) (ha : a ≤ 175) (hb : b ≤ 175)
    (h : fold key [i,j,k,a,b] = 10) :
    priceOK (fold price [i,j,k,a,b]) = false := by
  have ks : 10 ^^^ (key i ^^^ (key j ^^^ key k)) = key a ^^^ key b := by
    have eq : (key i ^^^ (key j ^^^ key k)) ^^^ (key a ^^^ key b) = 10 := by
      simpa only [fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero,Nat.xor_assoc] using h
    rw [Nat.xor_comm 10,← eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have hh := tested hij hjk (hka.trans ha)
  unfold triple at hh
  rw [ks] at hh
  have f := extract (pair_complete hab ha hb) hh (by omega)
  rw [show (256*a+b)/256 = a by omega,show (256*a+b) % 256 = b by omega] at f
  simpa only [fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero,Nat.xor_assoc] using f

private lemma padded {l : List ℕ} (h5 : l.length ≤ 5) (hs : l.Pairwise (· < ·))
    (hb : ∀ i ∈ l,i < 175) :
    ∃ i j k a b : ℕ, i ≤ j ∧ j ≤ k ∧ k ≤ a ∧ min 175 (a+1) ≤ b ∧ a ≤ 175 ∧ b ≤ 175 ∧
      ∀ f : ℕ → ℕ, f 175 = 0 → fold f l = fold f [i,j,k,a,b] := by
  rcases l with _|⟨i,_|⟨j,_|⟨k,_|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩⟩⟩⟩
  · refine ⟨175,175,175,175,175,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    intro f hf
    simp [fold,hf]
  · refine ⟨i,175,175,175,175,(hb i (by simp)).le,by decide,by decide,by decide,by decide,by decide,?_⟩
    intro f hf
    simp [fold,hf]
  · simp [List.pairwise_cons] at hs hb
    refine ⟨i,j,175,175,175,by omega,by omega,by decide,by decide,by decide,by decide,?_⟩
    intro f hf
    simp [fold,hf]
  · simp [List.pairwise_cons] at hs hb
    refine ⟨i,j,k,175,175,by omega,by omega,by omega,by decide,by decide,by decide,?_⟩
    intro f hf
    simp [fold,hf]
  · simp [List.pairwise_cons] at hs hb
    refine ⟨i,j,k,a,175,by omega,by omega,by omega,by omega,by omega,by decide,?_⟩
    intro f hf
    simp [fold,hf]
  · simp [List.pairwise_cons] at hs hb
    exact ⟨i,j,k,a,b,by omega,by omega,by omega,by omega,by omega,by omega,fun _ _ => rfl⟩
  · simp at h5; omega

theorem impossible {l : List ℕ} (hs : l.Pairwise (· < ·)) (hb : ∀ i ∈ l, i < 175)
    (h5 : l.length ≤ 5) (hk : fold key l = 10) : priceOK (fold price l) = false := by
  obtain ⟨i,j,k,a,b,hij,hjk,hka,hab,ha,hb',he⟩ := padded h5 hs hb
  rw [he key (by decide +kernel)] at hk
  rw [he price (by decide +kernel)]
  exact solve_pair hij hjk hka hab ha hb' hk

end OE
