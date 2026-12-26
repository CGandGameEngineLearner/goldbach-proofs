import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.Choose
import Conjectures.Erdos.DissociatedSevenOdds.CoreSplit

/-! Eight integers contain a balanced-free five avoiding one total. -/

namespace SevenOdd
open Finset
namespace Choose

variable {S U E : ZS} {a b c d x y z p h : ℤ}

private def ForcedB (S : ZS) (h : ℤ) : Prop :=
  ∀ P ⊆ S, P.card = 5 → BF P → P.sum id = h

private lemma appendB (bad : ForcedB S h) (hu : U ⊆ S) (hp : residue U p 2)
    (hx : x ∈ S) (hxp : ¬ 2 ∣ x-p) {Q : ZS} (hq : Q ⊆ U) (hn : Q.card = 4)
    (hf : BF Q) : x + Q.sum id = h := by
  have hm := (hp.mono hq).notMem hxp
  have hc : (insert x Q).card = 5 := by rw [card_insert_of_notMem hm, hn]
  have he := bad _ (insert_subset hx (hq.trans hu)) hc (hf.insert_of_residue (hp.mono hq) hxp)
  rwa [sum_insert hm, id_eq] at he

private lemma symmetricB (bad : ForcedB S h) (hu : U ⊆ S) (he : E ⊆ S)
    (hp : residue U p 2) (hq : residue E (p+1) 2) (ne : 2 ≤ E.card)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (ab : a < b) (bc : b < c) (cd : c < d) : a+d = b+c := by
  by_contra ha'
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ne
  have hf := four_bf ab bc cd ha'
  have hs := four_subset ha hb hc hd
  have hn := four_card ab bc cd
  have px := hq x hx
  have py := hq y hy
  have hx' := appendB bad hu hp (he hx) (by omega) hs hn hf
  have hy' := appendB bad hu hp (he hy) (by omega) hs hn hf
  exact ne (add_right_cancel (hx'.trans hy'.symm))

/-- A 3+2 selection has the parity of its triple. A wrong-parity target
can therefore block it only by forcing a collision of sums or gaps. -/
private lemma tripleB (bad : ForcedB S h) (hu : U ⊆ S) (he : E ⊆ S)
    (hp : residue U p 2) (hq : residue E (p+1) 2) (hh : ¬ 2 ∣ h-p)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (ab : a < b) (bc : b < c)
    (hx : x ∈ E) (hy : y ∈ E) (xy : x < y) :
    x+y = a+b ∨ x+y = a+c ∨ x+y = b+c ∨
    y-x = b-a ∨ y-x = c-a ∨ y-x = c-b := by
  by_contra! no
  let Q : ZS := {a,b,c}
  let R : ZS := {x,y}
  have hQ : Q ⊆ U := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hR : R ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
  have hd := (hp.mono hQ).disjoint (hq.mono hR) (by omega)
  have nQ : Q.card = 3 := card_eq_three.mpr ⟨a,b,c,ab.ne,(ab.trans bc).ne,bc.ne,rfl⟩
  have nR : R.card = 2 := card_pair xy.ne
  have hf := mixed nQ.le (hp.mono hQ) (hq x hx) (hq y hy) xy (by
    intro i hi j hj ij
    simp only [Q, mem_insert, mem_singleton] at hi hj
    omega)
  have hn : (Q ∪ R).card = 5 := by rw [card_union_of_disjoint hd,nQ,nR]
  have hs := bad _ (union_subset (hQ.trans hu) (hR.trans he)) hn hf
  rw [sum_union hd] at hs
  have pQ := (hp.mono hQ).sum
  have pR := (hq.mono hR).sum
  rw [nQ] at pQ
  rw [nR] at pR
  change Q.sum id + R.sum id = h at hs
  omega

/-- In a nonweak four, the two opposite triples share only a diameter.
Testing both choices of diameter leaves the two repeated gaps. -/
private lemma rigidB (bad : ForcedB S h) (hu : U ⊆ S) (he : E ⊆ S)
    (hp : residue U p 2) (hq : residue E (p+1) 2) (hh : ¬ 2 ∣ h-p)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (ab : a < b) (bc : b < c) (cd : c < d) (hs : a+d = b+c)
    (hx : x ∈ E) (hy : y ∈ E) (xy : x < y) :
    x+y = a+d ∨ y-x = b-a ∨ y-x = c-a := by
  have h₁ : x+y = a+d ∨ y-x = b-a ∨ y-x = c-a ∨ y-x = c-b := by
    have ht := tripleB bad hu he hp hq hh ha hb hc ab bc hx hy xy
    have hu' := tripleB bad hu he hp hq hh hb hc hd bc cd hx hy xy
    omega
  have h₂ : x+y = a+d ∨ y-x = b-a ∨ y-x = c-a ∨ y-x = d-a := by
    have ht := tripleB bad hu he hp hq hh ha hb hd ab (bc.trans cd) hx hy xy
    have hu' := tripleB bad hu he hp hq hh ha hc hd (ab.trans bc) cd hx hy xy
    omega
  omega

/-- Both repeated gaps on the second side must also be repeated on the
first. Their outer diameters then force the same center. -/
private lemma equalB (bad : ForcedB S h) (hu : U ⊆ S) (he : E ⊆ S)
    (hp : residue U p 2) (hq : residue E (p+1) 2) (hh : ¬ 2 ∣ h-p)
    (nu : 4 ≤ U.card) (ne : 4 ≤ E.card) : False := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd⟩ := four nu
  obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,yz,zw⟩ := four ne
  have hp' : residue U (p+1+1) 2 := by
    intro u h
    have := hp u h
    omega
  have su := symmetricB bad hu he hp hq (by omega) ha hb hc hd ab bc cd
  have se := symmetricB bad he hu hq hp' (by omega) hx hy hz hw xy yz zw
  have firstGap : y-x = b-a ∨ y-x = c-a := by
    have h₁ := rigidB bad hu he hp hq hh ha hb hc hd ab bc cd su hx hy xy
    have h₂ := rigidB bad hu he hp hq hh ha hb hc hd ab bc cd su hz hw zw
    omega
  have secondGap : z-x = b-a ∨ z-x = c-a := by
    have h₁ := rigidB bad hu he hp hq hh ha hb hc hd ab bc cd su hx hz (xy.trans yz)
    have h₂ := rigidB bad hu he hp hq hh ha hb hc hd ab bc cd su hy hw (yz.trans zw)
    omega
  have outer := rigidB bad hu he hp hq hh ha hb hc hd ab bc cd su hx hw
    ((xy.trans yz).trans zw)
  have pa := hp a ha
  have px := hq x hx
  omega

private lemma normalB (hp : residue U p 2) (hq : residue E (p+1) 2)
    (hl : E.card ≤ U.card) (he : 0 < E.card) (hn : 8 ≤ U.card + E.card) (h : ℤ) :
    ∃ P ⊆ U ∪ E, P.card = 5 ∧ BF P ∧ P.sum id ≠ h := by
  by_contra! bad
  have hu : U ⊆ U ∪ E := subset_union_left
  have he' : E ⊆ U ∪ E := subset_union_right
  by_cases h5 : 5 ≤ U.card
  · obtain ⟨x,hx⟩ := card_pos.mp he
    have px := hq x hx
    obtain ⟨Q,hQ,hc,hb,hne⟩ := selectFour U h5 (h-x)
    have := appendB bad hu hp (he' hx) (by omega) hQ hc hb
    omega
  by_cases hh : 2 ∣ h-p
  · refine equalB bad he' hu hq ?_ (by omega) (by omega) (by omega)
    intro x hx
    have := hp _ hx
    omega
  · exact equalB bad hu he' hp hq hh (by omega) (by omega)

end Choose

/-- Avoid a prescribed five-point total while keeping all pair sums distinct. -/
theorem selectB (S : ZS) (hn : 8 ≤ S.card) (h : ℤ) :
    ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ P.sum id ≠ h := by
  obtain ⟨s,_⟩ := split_exists S (by omega)
  obtain ⟨P,hP,hc,hb,hh⟩ := Choose.normalB s.left s.right s.large s.small
    (s.card ▸ hn) ((h-(5 : ℕ)*s.a)/s.m)
  refine ⟨affine s.a s.m P, (affine_mono hP).trans s.eq.symm.subset,
    (card_affine s.pos.ne').trans hc, (affine_BF s.pos.ne').mpr hb, ?_⟩
  rw [sum_affine s.pos.ne', hc]
  intro he
  apply hh
  rw [← he, add_sub_cancel_left, Int.mul_ediv_cancel_left _ s.pos.ne']

end SevenOdd
