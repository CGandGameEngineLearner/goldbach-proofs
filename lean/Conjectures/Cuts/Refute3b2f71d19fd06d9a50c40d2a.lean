import Mathlib
import Conjectures.TriangleLogSaving.Dn03.BoundAll
import Conjectures.TriangleLogSaving.Dn06.Sieve
import Conjectures.TriangleLogSaving.Dn04.Ledger
import Conjectures.TriangleLogSaving.Dn04.Projection
import Conjectures.Cuts.Refute3b2f71d19fd06d9a50c40d2a.Verdict

open Finset
open scoped Classical
noncomputable section
namespace DN32

lemma source : Sieve DN03.A (DN03.word false) face := by
  constructor
  · intro j hj
    have h := JDN.plausible_of DN03.checkedRows hj
    exact Bool.and_eq_true_iff.mp h
  · intro j hj
    exact rejects_false (mem_filter.mp hj).2

lemma payment {S T : Finset ℕ} (H : JD4.Hyp S T) {L : Book} {g : Ticket}
    (hc : Complete DN03.A L g) :
    ((g.coords L).map (sig S T)).sum = 0 := by
  apply JD4.degree H (d := g.d) (ks := g.coords L) (enoughSize hc.small) _ hc.uniq (exactRead hc)
  intro X Y H₁ j hj i hi hd
  have ha : j ∈ DN03.A := by
    rcases mem_union.mp hj with m|m
    · exact H₁.hs (mem_sdiff.mp m).1
    exact H₁.ht (mem_sdiff.mp m).1
  exact hc.cover j ha (hit_grain hi hd)

lemma projectedCost (Z : ℕ → ℤ) :
    (JDN.target.map fun j => JDN.cost j * Z j).sum = account Z := by
  rw [JD4.projected]
  simp only [account,rewards,charges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

lemma cleanRows {S : Finset ℕ} (hs : S ⊆ DN03.A) : ∀ x ∈ JDN.rows S, good x := by
  intro x hx
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
  obtain ⟨lo,hi,_,rough,_⟩ := (mem_filter.mp (hs hj)).2 x hxj
  exact ⟨lo,hi,rough⟩

def measured (R : Finset ℕ) : ℤ :=
  let hitPart := R.filter fun x => ∃ p ∈ Icc 2 x, p.Prime ∧ p ∣ x ∧ 82990547640 < p^3 ∧
    p^5 ≤ 82990547640^2
  let comp := R.filter fun x => ¬ x.Prime
  30*(hitPart.card : ℤ) + (R.card : ℤ) - 10*(comp.card : ℤ)

lemma measured_eq (R : Finset ℕ) : measured R = score R := by
  have h : (R.filter fun x => ∃ p ∈ Icc 2 x, p.Prime ∧ p ∣ x ∧ 82990547640 < p^3 ∧
      p^5 ≤ 82990547640^2) = R.filter hit := by
    ext x
    simp only [mem_filter,hit,n]
  simp only [measured,score,h]

lemma conclude {S T : Finset ℕ} (H : JD4.Hyp S T) (hp : 0 ≤ measured (JDN.rows S))
    (hn : measured (JDN.rows T) < 0) : False := by
  rw [measured_eq] at hp hn
  have bound : ∀ j ∈ DN03.A, j < K := fun _ h => mem_range.mp (mem_filter.mp h).1
  have z := useCertificate checked source bound H.hs H.ht H.hc (fun _ h => payment H h)
  have g := JD4.gap H
  rw [projectedCost] at g
  have balance : (0 : ℤ) = 2 * ((JDN.G T : ℤ) - JDN.G S) := z.symm.trans g
  have eq : score (JDN.rows S) - score (JDN.rows T) =
      10 * ((JDN.G S : ℤ) - JDN.G T) := score_gap (cleanRows H.hs) (cleanRows H.ht) H.hd
  omega

end DN32
end

theorem Conjectures.Cuts.Refute3b2f71d19fd06d9a50c40d2a : ¬ (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
let M := fun S : Finset ℕ =>
  let hit := (rows S).filter fun x => ∃ p ∈ Finset.Icc 2 x, p.Prime ∧ p ∣ x ∧ N < p^3 ∧ p^5 ≤ N^2
  let comp := (rows S).filter fun x => ¬ x.Prime
  30*(hit.card : ℤ) + ((rows S).card : ℤ) - 10*(comp.card : ℤ)
∃ S T : Finset ℕ, S ⊆ A ∧ T ⊆ A ∧ same S T ∧
  (∀ h ∈ Finset.range k, C S h = C T h) ∧ 0 ≤ M S ∧ M T < 0) := by
  rintro ⟨S,T,hS,hT,hd,hc,hp,hn⟩
  exact DN32.conclude (S := S) (T := T) ⟨hS,hT,hd,hc⟩ hp hn
