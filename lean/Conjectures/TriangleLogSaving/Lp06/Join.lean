import Conjectures.TriangleLogSaving.Lp06.Parity
open Finset
namespace BandProof

def respects (U : Fin 14 → Finset ℕ) (X Y : Finset ℕ) :=
  X ⊆ A ∧ Y ⊆ A ∧ same X Y ∧ ∀ i, (X ∩ U i).card % 2 = (Y ∩ U i).card % 2

def candidate (U : Fin 14 → Finset ℕ) : Prop :=
  ∃ (d : ℕ) (X Y : Finset ℕ), (d = 1 ∨ d = 2) ∧ respects U X Y ∧
    (X ∪ Y).card ≤ 4400 ∧ G X = G Y + d ∧ G Y ≤ 6000 ∧
    score X - score Y = 10 * (d : ℤ) ∧ |score Y| ≤ 8000

theorem intersectAdd (X Y Z : Finset ℕ) (h : Disjoint X Y) :
    ((X ∪ Y) ∩ Z).card = (X ∩ Z).card + (Y ∩ Z).card := by
  rw [union_inter_distrib_right,card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)]

theorem joinCandidates {U : Fin 14 → Finset ℕ} {V W : Finset ℕ}
    (sz : V.card ≤ 2200) (sw : W.card ≤ 2200) (di : Disjoint V W)
    (test : ∀ i, ((V ∩ U i).card + (W ∩ U i).card) % 2 = 0)
    {x y : ℤ} (ha : feasible V x) (hb : feasible W y) (d : ℕ) (hd : d = 1 ∨ d = 2)
    (he : x+y = (d : ℤ)) : candidate U := by
  obtain ⟨S,T,a,b,st,r,m,g,t,_,gb,_,tb⟩ := ha
  obtain ⟨L,R,c,f,lr,u,n,h,k,_,gf,_,tf⟩ := hb
  rw [← r,← u,disjoint_union_left,disjoint_union_right,disjoint_union_right] at di
  have aa := gAdd a c di.1.1
  have bb := gAdd b f di.2.2
  have dxy : Disjoint (S ∪ L) (T ∪ R) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨st,di.1.2⟩,di.2.1.symm,lr⟩
  have united : (S ∪ L) ∪ (T ∪ R) = V ∪ W := by
    rw [← r,← u]
    ac_rfl
  refine ⟨d,S ∪ L,T ∪ R,hd,⟨union_subset a c,union_subset b f,
    sameAdd a b c f di.1.1 di.2.2 m n,?_⟩,?_,by omega,by omega,?_,?_⟩
  · intro i
    have far : Disjoint V W := by
      rw [← r,← u,disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact di
    have ht := intersectAdd (S ∪ L) (T ∪ R) (U i) dxy
    rw [united,intersectAdd V W _ far] at ht
    have q := test i
    omega
  · rw [united]
    exact (card_union_le _ _).trans (by omega)
  · rw [mAdd a c di.1.1,mAdd b f di.2.2]
    omega
  · rw [mAdd b f di.2.2]
    exact (abs_add_le _ _).trans (by omega)

set_option maxHeartbeats 650000 in
theorem any_checks {p q : Fin 4 → ℕ} {S T P Q : Atom → Finset ℕ}
    (ha : valid p S T) (hb : valid q P Q)
    (hc : ∀ a b, Disjoint (S a ∪ T a) (P b ∪ Q b)) (U : Fin 14 → Finset ℕ) :
    candidate U := by
  obtain ⟨u,v,h,ht⟩ := Parity.find U ha.2.1 hb.2.1
  have dis : Disjoint (route S T u) (route P Q v) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (hc i j) hi hj
  have go {x y : ℤ} := @joinCandidates U (route S T u) (route P Q v)
    (route_size ha u) (route_size hb v) dis ht x y
  rcases flex ha u with ⟨s,a⟩|a|⟨a,b⟩ <;> rcases flex hb v with ⟨t,c⟩|c|⟨c,f⟩
  · exact (h.elim (fun e => e s) (fun e => e t)).elim
  · exact go a c 1 (.inl rfl) (by decide)
  · exact go a c 2 (.inr rfl) (by decide)
  · exact go a c 1 (.inl rfl) (by decide)
  · exact go a c 2 (.inr rfl) (by decide)
  · exact go a f 1 (.inl rfl) (by decide)
  · exact go a c 2 (.inr rfl) (by decide)
  · exact go b c 1 (.inl rfl) (by decide)
  · exact go a f 2 (.inr rfl) (by decide)

end BandProof
