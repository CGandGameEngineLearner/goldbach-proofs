import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.Choose
import Conjectures.Erdos.DissociatedSevenOdds.CoreSplit

/-! Six integers contain a balanced-free four avoiding a triple and a total. -/

namespace SevenOdd
open Finset
namespace Choose

variable {S U E : ZS} {a b c d x y z p t h : ℤ}

private def Forced (S : ZS) (t h : ℤ) : Prop :=
  ∀ Q ⊆ S, Q.card = 4 → BF Q → t ∈ sums 3 Q ∨ Q.sum id = h

private lemma tripleA (bad : Forced S t h) (hu : U ⊆ S) (hp : residue U p 2)
    (hx : x ∈ S) (hxp : ¬ 2 ∣ x-p)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    t = a+b+c ∨ t = x+a+b ∨ t = x+a+c ∨ t = x+b+c ∨ x+a+b+c = h := by
  let R : ZS := {a,b,c}
  have hR : R ⊆ U :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hr : R.card = 3 := card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  have hxn := (hp.mono hR).notMem hxp
  have hn : (insert x R).card = 4 := by rw [card_insert_of_notMem hxn, hr]
  have hf := (bf_of_card_le_three hr.le).insert_of_residue (hp.mono hR) hxp
  have hs : (insert x R).sum id = x+a+b+c := by
    rw [sum_insert hxn, id_eq]
    unfold R
    rw [sum_insert (by simp [ab,ac]), sum_pair bc]
    simp only [id_eq]
    omega
  rcases bad _ (insert_subset hx (hR.trans hu)) hn hf with ht | ht
  · have hm := miss_triple hn ht
    rw [hs] at hm
    simp only [R, mem_insert, mem_singleton] at hm
    omega
  · omega

/-- A fixed first point leaves three choices after removing its forbidden partner. -/
private lemma largeA (bad : Forced S t h) (hu : U ⊆ S) (hp : residue U p 2)
    (hx : x ∈ S) (hxp : ¬ 2 ∣ x-p) (hn : 5 ≤ U.card) : False := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  have hr : 3 ≤ ((U.erase a).erase (t-x-a)).card := by
    apply le_trans _ pred_card_le_card_erase
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨b,hb,c,hc,d,hd,bc,cd⟩ := three hr
  simp only [mem_erase] at hb hc hd
  have h₁ := tripleA bad hu hp hx hxp ha hb.2.2 hc.2.2 hb.2.1.symm hc.2.1.symm bc.ne
  have h₂ := tripleA bad hu hp hx hxp ha hb.2.2 hd.2.2 hb.2.1.symm hd.2.1.symm (bc.trans cd).ne
  have h₃ := tripleA bad hu hp hx hxp ha hc.2.2 hd.2.2 hc.2.1.symm hd.2.1.symm cd.ne
  have pa := hp _ ha
  have pb := hp _ hb.2.2
  have pc := hp _ hc.2.2
  have pd := hp _ hd.2.2
  omega

/-- With four points in one class, failure forces a repeated pair sum. -/
private lemma forcePair (bad : Forced S t h) (hu : U ⊆ S) (hp : residue U p 2)
    (hx : x ∈ S) (hxp : ¬ 2 ∣ x-p)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (ab : a < b) (bc : b < c) (cd : c < d) : t = x+a+d := by
  have h₁ := tripleA bad hu hp hx hxp ha hb hc ab.ne (ab.trans bc).ne bc.ne
  have h₂ := tripleA bad hu hp hx hxp ha hb hd ab.ne (by omega) (bc.trans cd).ne
  have h₃ := tripleA bad hu hp hx hxp ha hc hd (ab.trans bc).ne (by omega) cd.ne
  have h₄ := tripleA bad hu hp hx hxp hb hc hd bc.ne (bc.trans cd).ne cd.ne
  have pa := hp _ ha
  have pb := hp _ hb
  have pc := hp _ hc
  have pd := hp _ hd
  omega

private lemma pairA (bad : Forced S t h) (hu : U ⊆ S) (he : E ⊆ S)
    (hp : residue U p 2) (hq : residue E (p+1) 2)
    (ht : 2 ∣ t-p) (hh : ¬ 2 ∣ h)
    (ha : a ∈ U) (hb : b ∈ U) (ab : a < b) (hx : x ∈ E) (hy : y ∈ E) (xy : x < y) :
    a+b = x+y ∨ b-a = y-x ∨ t = a+x+y ∨ t = b+x+y := by
  by_cases e : a+b = x+y
  · exact Or.inl e
  by_cases g : b-a = y-x
  · exact Or.inr (Or.inl g)
  have hu' : ({a,b} : ZS) ⊆ U := insert_subset ha (singleton_subset_iff.mpr hb)
  have he' : ({x,y} : ZS) ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
  have hd := (hp.mono hu').disjoint (hq.mono he') (by omega)
  have hf := mixed (show ({a,b} : ZS).card ≤ 3 by rw [card_pair ab.ne]; omega)
    (hp.mono hu') (hq x hx) (hq y hy) xy (by
      intro i hi j hj hij
      simp only [mem_insert, mem_singleton] at hi hj
      omega)
  have hn : (({a,b} : ZS) ∪ {x,y}).card = 4 := by
    rw [card_union_of_disjoint hd, card_pair ab.ne, card_pair xy.ne]
  have hs : (({a,b} : ZS) ∪ {x,y}).sum id = a+b+(x+y) := by
    rw [sum_union hd, sum_pair ab.ne, sum_pair xy.ne]
    rfl
  have pa := hp _ ha
  have pb := hp _ hb
  have px := hq _ hx
  have py := hq _ hy
  rcases bad _ (union_subset (hu'.trans hu) (he'.trans he)) hn hf with ht' | ht'
  · have hm := miss_triple hn ht'
    rw [hs] at hm
    simp only [mem_union, mem_insert, mem_singleton] at hm
    omega
  · omega

private lemma force_first
    (ab : a < b) (bc : b < c) (xy : x < y) (yz : y < z)
    (h₁ : a+b = x+y ∨ a+b = x+z ∨ a+b = y+z)
    (h₂ : a+c = x+y ∨ a+c = x+z ∨ a+c = y+z)
    (h₃ : b+c = x+y ∨ b+c = x+z ∨ b+c = y+z) : a = x := by
  omega

/-- In the equal split the two triples cannot have identical pair-sum sets. -/
private lemma equalA (bad : Forced S t h) (hu : U ⊆ S) (he : E ⊆ S)
    (hp : residue U p 2) (hq : residue E (p+1) 2)
    (ht : 2 ∣ t-p) (nu : 3 ≤ U.card) (ne : 3 ≤ E.card) : False := by
  obtain ⟨a,ha,b,hb,c,hc,ab,bc⟩ := three nu
  obtain ⟨x,hx,y,hy,z,hz,xy,yz⟩ := three ne
  have pa := hp a ha
  have pb := hp b hb
  have pc := hp c hc
  have px := hq x hx
  have py := hq y hy
  have pz := hq z hz
  have sumU : t = a+b+c := by
    have h₁ := tripleA bad hu hp (he hx) (by omega) ha hb hc ab.ne (ab.trans bc).ne bc.ne
    have h₂ := tripleA bad hu hp (he hy) (by omega) ha hb hc ab.ne (ab.trans bc).ne bc.ne
    omega
  by_cases hh : 2 ∣ h
  · have hit {i : ℤ} (hi : i ∈ U) : t-i = x+y ∨ t-i = x+z ∨ t-i = y+z := by
      have pi := hp _ hi
      have := tripleA bad he hq (hu hi) (by omega) hx hy hz xy.ne (xy.trans yz).ne yz.ne
      omega
    have hac := hit hb
    have hab := hit hc
    have hbc := hit ha
    rw [show t-b = a+c by omega] at hac
    rw [show t-c = a+b by omega] at hab
    rw [show t-a = b+c by omega] at hbc
    have := force_first ab bc xy yz hab hac hbc
    omega
  · have hit {i j : ℤ} (hi : i ∈ E) (hj : j ∈ E) (ij : i < j) :
        i+j = a+b ∨ i+j = a+c ∨ i+j = b+c := by
      have h₁ := pairA bad hu he hp hq ht hh ha hb ab hi hj ij
      have h₂ := pairA bad hu he hp hq ht hh ha hc (ab.trans bc) hi hj ij
      omega
    have := force_first xy yz ab bc (hit hx hy xy) (hit hx hz (xy.trans yz)) (hit hy hz yz)
    omega

private lemma normalA (hp : residue U p 2) (hq : residue E (p+1) 2)
    (hl : E.card ≤ U.card) (he : 0 < E.card) (hn : 6 ≤ U.card + E.card) (t h : ℤ) :
    ∃ Q ⊆ U ∪ E, Q.card = 4 ∧ BF Q ∧ t ∉ sums 3 Q ∧ Q.sum id ≠ h := by
  by_contra! bad
  have hf : Forced (U ∪ E) t h := fun Q hQ hc hb =>
    or_iff_not_imp_left.mpr (bad Q hQ hc hb)
  have hu : U ⊆ U ∪ E := subset_union_left
  have he' : E ⊆ U ∪ E := subset_union_right
  by_cases h5 : 5 ≤ U.card
  · obtain ⟨x,hx⟩ := card_pos.mp he
    have px := hq x hx
    exact largeA hf hu hp (he' hx) (by omega) h5
  by_cases h4 : 4 ≤ U.card
  · obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd⟩ := four h4
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
    have px := hq x hx
    have py := hq y hy
    have hx' := forcePair hf hu hp (he' hx) (by omega) ha hb hc hd ab bc cd
    have hy' := forcePair hf hu hp (he' hy) (by omega) ha hb hc hd ab bc cd
    omega
  by_cases ht : 2 ∣ t-p
  · exact equalA hf hu he' hp hq ht (by omega) (by omega)
  · refine equalA hf he' hu hq ?_ (by omega) (by omega) (by omega)
    intro x hx
    have := hp _ hx
    omega

lemma recover {a m z v : ℤ} (hm : m ≠ 0) (he : a+m*z = v) : (v-a)/m = z := by
  rw [← he, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hm]

end Choose

/-- Avoid a prescribed triple sum and a prescribed total simultaneously. -/
theorem selectA (S : ZS) (hn : 6 ≤ S.card) (t h : ℤ) :
    ∃ Q ⊆ S, Q.card = 4 ∧ BF Q ∧ t ∉ sums 3 Q ∧ Q.sum id ≠ h := by
  obtain ⟨s,_⟩ := split_exists S (by omega)
  obtain ⟨Q,hQ,hc,hb,ht,hh⟩ := Choose.normalA s.left s.right s.large s.small
    (s.card ▸ hn) ((t-(3 : ℕ)*s.a)/s.m) ((h-(4 : ℕ)*s.a)/s.m)
  refine ⟨affine s.a s.m Q, (affine_mono hQ).trans s.eq.symm.subset,
    (card_affine s.pos.ne').trans hc, (affine_BF s.pos.ne').mpr hb, ?_, ?_⟩
  · rw [affine_sums s.pos.ne', mem_affine]
    rintro ⟨z,hz,he⟩
    apply ht
    rw [Choose.recover s.pos.ne' he]
    exact hz
  · rw [sum_affine s.pos.ne', hc]
    exact fun he => hh (Choose.recover s.pos.ne' he).symm

end SevenOdd
