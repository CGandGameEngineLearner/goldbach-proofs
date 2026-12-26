import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band10A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section PaidExponent. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PaidBlock

namespace FiveCycle.PaidExponent

variable {a b d X E p e : ℕ} {S : Finset ℕ}

set_option maxHeartbeats 600000 in
def Kills (d E : ℕ) : Prop := ∃ u : ℕ, Odd u ∧ ∀ x : ℕ, x.Coprime d → x^(E*u) ≡ 1 [MOD d]

set_option maxHeartbeats 600000 in
theorem mul (ha : Kills a E) (hb : Kills b E) (hc : a.Coprime b) : Kills (a*b) E := by
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨v,hv,hb⟩ := hb
  refine ⟨u*v,hu.mul hv,fun x hx => (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ?_⟩
  obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_right.mp hx
  constructor
  · rw [← mul_assoc,pow_mul]
    simpa only [one_pow] using (ha x hx).pow v
  · rw [mul_comm u v,← mul_assoc,pow_mul]
    simpa only [one_pow] using (hb x hy).pow u

set_option maxHeartbeats 600000 in
theorem totient {u : ℕ} (hu : Odd u) (h : Nat.totient d ∣ E*u) : Kills d E := by
  obtain ⟨k,hk⟩ := h
  refine ⟨u,hu,fun x hx => ?_⟩
  rw [hk,pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hx).pow k

set_option maxHeartbeats 600000 in
theorem prime (hp : p.Prime) (ho : Odd p) (h : 2^(p-1).factorization 2 ∣ E) :
    Kills (p^e) E := by
  rcases Nat.eq_zero_or_pos e with rfl|he
  · exact ⟨1,by decide,by simp [Nat.ModEq,Nat.mod_one]⟩
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have ht : Odd (ordCompl[2] (p-1)) := Nat.odd_iff.mpr (by
    have hh := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    omega)
  apply totient ((show Odd (p^(e-1)) from ho.pow).mul ht)
  rw [Nat.totient_prime_pow hp he]
  have hh := Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
  calc
    _ = 2^(p-1).factorization 2 * (p^(e-1)*ordCompl[2] (p-1)) := by
      rw [mul_left_comm (2^_),hh]
    _ ∣ _ := mul_dvd_mul h dvd_rfl

set_option maxHeartbeats 600000 in
theorem supported (X : ℕ) (hs : Primes S) (ho : 2 ∉ S)
    (h : ∀ p ∈ S, 2^(p-1).factorization 2 ∣ E) : Kills (block X S) E := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp [block,Nat.ModEq,Nat.mod_one]⟩
  | @insert p S hp ih =>
    have hm := Finset.mem_insert_self p S
    have hu := hs p hm
    have hn : Odd p := Nat.odd_iff.mpr (hu.eq_two_or_odd.resolve_left (by rintro rfl; contradiction))
    have hS : Primes S := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [block,Finset.prod_insert hp]
    exact mul (prime hu hn (h p hm)) (ih hS
      (fun hh => ho (Finset.mem_insert_of_mem hh)) (fun q hq => h q (Finset.mem_insert_of_mem hq)))
      ((PaidBlock.coprime hS hu hp X).pow_left _)

set_option maxHeartbeats 600000 in
theorem exponent [NeZero d] (hE : 0 < E) (h : Kills d E) :
    2^(Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ E := by
  obtain ⟨u,hu,h⟩ := h
  have hp : u ≠ 0 := by obtain ⟨k,hk⟩ := hu; omega
  have hd : Monoid.exponent (ZMod d)ˣ ∣ E*u := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    have he := (ZMod.natCast_eq_natCast_iff _ _ d).mpr (h _ (ZMod.val_coe_unit_coprime x))
    rw [Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_one] at he
    exact Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_one]; exact he)
  have he : Monoid.exponent (ZMod d)ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hh := ((Nat.factorization_le_iff_dvd he (mul_ne_zero hE.ne' hp)).mpr hd) 2
  rw [Nat.factorization_mul hE.ne' hp,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
    (by have := Nat.odd_iff.mp hu; omega : ¬2 ∣ u),add_zero] at hh
  exact (pow_dvd_pow 2 hh).trans (Nat.ordProj_dvd E 2)

end FiveCycle.PaidExponent
end

/- Upstream section PaidModulus. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PaidBlock FiveCycle.NeighbourFullNeighbours FiveCycle.NeighbourProduct

namespace FiveCycle.PaidModulus

set_option maxHeartbeats 600000 in
structure Supports (X : ℕ) where
  A : Finset ℕ
  B : Finset ℕ
  ha : Primes A
  hb : Primes B
  oddA : 2 ∉ A
  oddB : 2 ∉ B
  disj : Disjoint A B
  fixed : 5 ∉ A ∧ 5 ∉ B ∧ 7 ∈ A ∧ 11 ∈ A ∧ 13 ∈ A ∧ 3 ∈ B
  large : 13 ≤ X

variable {X p E : ℕ} (s : Supports X)

set_option maxHeartbeats 600000 in
abbrev left := block X s.A
set_option maxHeartbeats 600000 in
abbrev right := block X s.B
set_option maxHeartbeats 600000 in
def d := 80 * left s * right s

set_option maxHeartbeats 600000 in
theorem positive : 0 < d s :=
  Nat.mul_pos (Nat.mul_pos (by decide) (pos X s.ha)) (pos X s.hb)

set_option maxHeartbeats 600000 in
theorem size : d s ≤ 80*X^(s.A.card+s.B.card) := by
  have hx : 0 < X := lt_of_lt_of_le (by decide) s.large
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (PaidBlock.size hx _)) (PaidBlock.size hx _)

set_option maxHeartbeats 600000 in
theorem coprime (hp : p.Prime) (ho : 2 ≠ p) (h5 : 5 ≠ p) (ha : p ∉ s.A) (hb : p ∉ s.B) :
    p.Coprime (d s) := by
  have h16 : p.Coprime 16 := ((Nat.coprime_primes Nat.prime_two hp).mpr ho).symm.pow_right 4
  have h80 : p.Coprime 80 := h16.mul_right ((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr h5).symm
  exact (h80.mul_right (PaidBlock.coprime s.ha hp ha X)).mul_right
    (PaidBlock.coprime s.hb hp hb X)

set_option maxHeartbeats 600000 in
theorem fixed : 7*11*13 ∣ left s ∧ 3 ∣ right s := by
  obtain ⟨_,_,h7,h11,h13,h3⟩ := s.fixed
  have hx := s.large
  have h2 : 7*11 ∣ left s := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    (contains (by decide) h7 (by omega)) (contains (by decide) h11 (by omega))
  exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 (contains (by decide) h13 hx),
    contains (by decide) h3 (by omega)⟩

set_option maxHeartbeats 600000 in
theorem small : 16*3*5*7*11*13 ∣ d s :=
  (show 16*3*5*7*11*13 = 80*(7*11*13)*3 by decide).symm ▸
    mul_dvd_mul (mul_dvd_mul (dvd_refl 80) (fixed s).1) (fixed s).2

set_option maxHeartbeats 600000 in
theorem target : ∃ t : ℕ, Residues t ∧ t^4 ≡ 1 [MOD d s] ∧
    t ≡ 1 [MOD 4*left s] ∧ 2*right s ∣ t+1 :=
  PaidSigns.target (odd s.ha s.oddA X) (odd s.hb s.oddB X)
    (disjoint s.ha s.hb s.disj X) (PaidBlock.coprime s.ha (by decide) s.fixed.1 X)
    (PaidBlock.coprime s.hb (by decide) s.fixed.2.1 X) (fixed s).1 (fixed s).2

private theorem exponent80 (h4 : 4 ∣ E) : PaidExponent.Kills 80 E := by
  refine ⟨1, by decide, fun x hx => ?_⟩
  have hm := Nat.mod_modEq x 80
  have hc : (x % 80).Coprime 80 := hm.gcd_eq.trans hx
  have ht : ∀ z : Fin 80, z.val.Coprime 80 → z.val^4 ≡ 1 [MOD 80] := by decide
  have h : x^4 ≡ 1 [MOD 80] := (hm.symm.pow 4).trans (ht ⟨x % 80, Nat.mod_lt _ (by decide)⟩ hc)
  obtain ⟨y, hy⟩ := h4
  rw [mul_one, hy, pow_mul]
  simpa only [one_pow] using h.pow y

set_option maxHeartbeats 600000 in
theorem power (he : 0 < E) (h4 : 4 ∣ E)
    (ht : ∀ q ∈ s.A ∪ s.B, 2^(q-1).factorization 2 ∣ E) :
    2^(Monoid.exponent (ZMod (d s))ˣ).factorization 2 ∣ E := by
  letI : NeZero (d s) := ⟨(positive s).ne'⟩
  have hc : Nat.Coprime 80 (left s) :=
    ((odd s.ha s.oddA X).coprime_two_left.pow_left 4).mul_left
      (PaidBlock.coprime s.ha (by decide) s.fixed.1 X)
  have hc' : Nat.Coprime 80 (right s) :=
    ((odd s.hb s.oddB X).coprime_two_left.pow_left 4).mul_left
      (PaidBlock.coprime s.hb (by decide) s.fixed.2.1 X)
  have h8 := exponent80 h4
  exact PaidExponent.exponent he (PaidExponent.mul
    (PaidExponent.mul h8 (PaidExponent.supported X s.ha s.oddA
      (fun p hp => ht p (Finset.mem_union_left _ hp))) hc)
    (PaidExponent.supported X s.hb s.oddB (fun p hp => ht p (Finset.mem_union_right _ hp)))
    (hc'.mul_left (disjoint s.ha s.hb s.disj X)))

end FiveCycle.PaidModulus
end

/- Upstream section PaidPoint. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PaidBlock FiveCycle.PaidModulus
open FiveCycle.NeighbourFullNeighbours FiveCycle.NeighbourProduct

namespace FiveCycle.PaidPoint

variable {X n p t : ℕ} {S B : Finset ℕ} {s : Supports X}

set_option maxHeartbeats 600000 in
theorem split (hn : 0 < n) (hu : n ≤ X)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ B ∨ q ∈ S ∧ ¬q^2 ∣ n) :
    ∃ m r : ℕ, n = m*r ∧ m ∣ block X B ∧ r ∣ modulus S ∧ m.Coprime r := by
  let T := n.primeFactors \ B
  have ht (q : ℕ) (hq : q ∈ T) : q.Prime ∧ q ∈ S ∧ ¬q^2 ∣ n := by
    obtain ⟨he,hb⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp he
    exact ⟨hp,(h q hp hd).resolve_left hb⟩
  have hd : modulus T ∣ n := (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x)
    (Finset.sdiff_subset : T ⊆ n.primeFactors)).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨m,hm⟩ := hd
  rw [mul_comm] at hm
  have hc (q) (hq : q ∈ T) : ¬q ∣ m := by
    intro hd
    exact (ht q hq).2.2 (by rw [hm,sq]; exact mul_dvd_mul hd (Finset.dvd_prod_of_mem id hq))
  have hs : T ⊆ S := fun q hq => (ht q hq).2.1
  have hp : 0 < m := Nat.pos_of_dvd_of_pos (by rw [hm]; exact dvd_mul_right _ _) hn
  have hd' : m ∣ n := hm.symm ▸ dvd_mul_right m (modulus T)
  refine ⟨m,modulus T,hm,absorbs hp ((Nat.le_of_dvd hn hd').trans hu) ?_,
    Finset.prod_dvd_prod_of_subset _ _ _ hs,Nat.coprime_prod_right_iff.mpr ?_⟩
  · intro q hq hqm
    by_contra hb
    exact hc q (Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hq,hqm.trans hd',hn.ne'⟩,hb⟩) hqm
  · exact fun q hq => ((ht q hq).1.coprime_iff_not_dvd.mpr (hc q hq)).symm

set_option maxHeartbeats 600000 in
structure Covers (s : Supports X) (p : ℕ) (S : Finset ℕ) : Prop where
  sign : Residues p
  high : p+1 ≤ X
  pred : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p-1 → q ∈ s.A
  succ : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ s.B ∨ q ∈ S ∧ ¬q^2 ∣ p+1

set_option maxHeartbeats 600000 in
theorem old (h : Covers s p S) (ht : t ≡ 1 [MOD 4*left s]) (hb : 2*right s ∣ t+1) :
    OldConditions p t (d s) (modulus S) := by
  have h8 := h.sign.1
  have hu := h.high
  let a := (p-1)/4
  let b := (p+1)/2
  have ha : p-1 = 4*a := by unfold a; omega
  have he : p+1 = 2*b := by unfold b; omega
  have hd : a ∣ p-1 := ha.symm ▸ dvd_mul_left a 4
  have hd' : b ∣ p+1 := he.symm ▸ dvd_mul_left b 2
  have hpa : a ∣ left s := by
    refine absorbs (by omega) (by omega) fun q hq hqa =>
      h.pred q hq ?_ (hqa.trans hd)
    intro hh; subst q
    omega
  have hpb : ∀ q : ℕ, q.Prime → q ∣ b → q ∈ s.B ∨ q ∈ S ∧ ¬q^2 ∣ b := by
    intro q hq hqb
    rcases h.succ q hq (by intro hh; subst q; omega) (hqb.trans hd') with hh|⟨hs,hn⟩
    · exact .inl hh
    · exact .inr ⟨hs,fun h => hn (h.trans hd')⟩
  obtain ⟨m,r,hm,hl,hr,hc⟩ := split (by omega : 0 < b) (by omega : b ≤ X) hpb
  have h2 : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    have hh : 2 ∣ b := h.trans (hm.symm ▸ dvd_mul_left r m)
    omega
  have h1 : p-1 ∣ 4*left s := by rw [ha]; exact mul_dvd_mul dvd_rfl hpa
  have h4 : 4*left s ∣ d s :=
    (mul_dvd_mul (by decide : 4 ∣ 80) (dvd_refl _)).trans (dvd_mul_right _ _)
  have h3 : 2*m ∣ 2*right s := mul_dvd_mul dvd_rfl hl
  have h6 : 2*right s ∣ d s := mul_dvd_mul
    ((by decide : 2 ∣ 80).trans (dvd_mul_right _ _)) dvd_rfl
  exact ⟨h1.trans h4,ht.of_dvd h1,2*m,r,by rw [he,hm,mul_assoc],
    h3.trans h6,hr,h2.mul_left hc,h3.trans hb⟩

end FiveCycle.PaidPoint
end

/- Upstream section PaidSeparate. -/
section
namespace FiveCycle.PaidSeparate

set_option maxHeartbeats 600000 in
theorem separate {p q : ℕ} (hp : p.Prime) (hr : NeighbourFullNeighbours.Residues p)
    (hq : NeighbourFullNeighbours.Residues q) (h : q+1 < 4*p) :
    ¬p ∣ q-1 ∧ ¬p ∣ q+1 := by
  have hp8 := hr.1
  have hq8 := hq.1
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hc2 : Nat.Coprime 2 p := hpOdd.coprime_two_left
  have hc4 : Nat.Coprime 4 p := hc2.pow_left 2
  constructor
  · intro hd
    have hFour : 4 ∣ q-1 := by omega
    have hDvd := hc4.mul_dvd_of_dvd_of_dvd hFour hd
    have hLe := Nat.le_of_dvd (by omega : 0 < q-1) hDvd
    omega
  · intro hd
    have hEven : 2 ∣ q+1 := by omega
    obtain ⟨k,hk⟩ := hc2.mul_dvd_of_dvd_of_dvd hEven hd
    have hk0 : 0 < k := by
      by_contra! hZero
      simp [show k = 0 by omega] at hk
    have hk2 : k < 2 := by
      by_contra! hTwo
      have hMul := Nat.mul_le_mul_left (2*p) hTwo
      have hEq : 2*p*2 = 4*p := by omega
      omega
    rw [show k = 1 by omega, mul_one] at hk
    omega

end FiveCycle.PaidSeparate
end

/- Upstream section PaidFamily. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PaidModulus FiveCycle.PaidPoint FiveCycle.NeighbourFullNeighbours

namespace FiveCycle.PaidFamily

set_option maxHeartbeats 600000 in
structure Family (X : ℕ) where
  W : Finset ℕ
  S : Finset ℕ
  nonempty : W.Nonempty
  prime : Primes W
  signs : ∀ p ∈ W, 13 < p ∧ Residues p
  interval : ∀ p ∈ W, p+1 ≤ X ∧ X < 4*p
  compatible : ∀ p ∈ W, ∀ q ∈ W, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p-1 → ¬r ∣ q+1
  carries : ∀ r ∈ S, r.Prime ∧ 3 < r ∧ ∃ q ∈ W, r ∣ q+1
  simple : ∀ r ∈ S, ∀ q ∈ W, ¬r^2 ∣ q+1

variable {X r p : ℕ} (f : Family X)

set_option maxHeartbeats 600000 in
def pred := (f.W.biUnion fun p => (p-1).primeFactors).erase 2
set_option maxHeartbeats 600000 in
def succ := (f.W.biUnion fun p => (p+1).primeFactors).erase 2 \ f.S
set_option maxHeartbeats 600000 in
def labels (p : ℕ) := (p+1).primeFactors ∩ f.S

set_option maxHeartbeats 600000 in
theorem mem_pred : r ∈ pred f ↔ r ≠ 2 ∧ r.Prime ∧ ∃ p ∈ f.W, r ∣ p-1 := by
  rw [pred,Finset.mem_erase,Finset.mem_biUnion]
  constructor
  · rintro ⟨hl,p,hp,h⟩
    exact ⟨hl,Nat.prime_of_mem_primeFactors h,p,hp,Nat.dvd_of_mem_primeFactors h⟩
  · rintro ⟨hl,hr,p,hp,hd⟩
    have hh := (f.signs p hp).1
    exact ⟨hl,p,hp,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩

set_option maxHeartbeats 600000 in
theorem mem_succ : r ∈ succ f ↔ r ≠ 2 ∧ r.Prime ∧ r ∉ f.S ∧ ∃ p ∈ f.W, r ∣ p+1 := by
  rw [succ,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨hl,p,hp,h⟩,hs⟩
    exact ⟨hl,Nat.prime_of_mem_primeFactors h,hs,p,hp,Nat.dvd_of_mem_primeFactors h⟩
  · rintro ⟨hl,hr,hs,p,hp,hd⟩
    exact ⟨⟨hl,p,hp,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩,hs⟩

set_option maxHeartbeats 600000 in
def supports : Supports X where
  A := pred f
  B := succ f
  ha _ h := ((mem_pred f).mp h).2.1
  hb _ h := ((mem_succ f).mp h).2.1
  oddA h := ((mem_pred f).mp h).1 rfl
  oddB h := ((mem_succ f).mp h).1 rfl
  disj := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hr'
    obtain ⟨h2,hprime,p,hp,hd⟩ := (mem_pred f).mp hr
    obtain ⟨_,_,_,q,hq,he⟩ := (mem_succ f).mp hr'
    exact f.compatible p hp q hq r hprime h2 hd he
  fixed := by
    obtain ⟨p,hp⟩ := f.nonempty
    obtain ⟨hl,_,h3,h5,h7,h11,h13⟩ := f.signs p hp
    have hn : 3 ∉ f.S := fun h => (Nat.lt_irrefl 3) (f.carries 3 h).2.1
    have hpa : 5 ∉ pred f := by
      intro h
      obtain ⟨_,_,q,hq,hd⟩ := (mem_pred f).mp h
      have ht := (f.signs q hq).2.2.2.1
      omega
    have hpb : 5 ∉ succ f := by
      intro h
      obtain ⟨_,_,_,q,hq,hd⟩ := (mem_succ f).mp h
      have ht := (f.signs q hq).2.2.2.1
      omega
    refine ⟨hpa,hpb,?_⟩
    rw [mem_pred,mem_pred,mem_pred,mem_succ]
    exact ⟨⟨by decide,by decide,p,hp,by clear * - h7; omega⟩,
      ⟨by decide,by decide,p,hp,by clear * - h11; omega⟩,⟨by decide,by decide,p,hp,by clear * - h13; omega⟩,
      by decide,by decide,hn,p,hp,by clear * - h3; omega⟩
  large := by
    obtain ⟨p,hp⟩ := f.nonempty
    have hh := (f.signs p hp).1
    have he := (f.interval p hp).1
    omega

set_option maxHeartbeats 600000 in
abbrev modulusD := d (supports f)

set_option maxHeartbeats 600000 in
theorem covers (hp : p ∈ f.W) : Covers (supports f) p (labels f p) := by
  refine ⟨(f.signs p hp).2,(f.interval p hp).1,fun q hq h2 hd =>
    (mem_pred f).mpr ⟨h2,hq,p,hp,hd⟩,?_⟩
  intro q hq h2 hd
  by_cases hs : q ∈ f.S
  · exact .inr ⟨Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩,hs⟩,
      f.simple q hs p hp⟩
  · exact .inl ((mem_succ f).mpr ⟨h2,hq,hs,p,hp,hd⟩)

set_option maxHeartbeats 600000 in
theorem high (hr : r ∈ f.S) : ¬r ∣ modulusD f := by
  obtain ⟨hpr,h3,q,hq,he⟩ := f.carries r hr
  apply hpr.coprime_iff_not_dvd.mp
  have hn : 5 ≠ r := by
    rintro rfl
    have := (f.signs q hq).2.2.2.1
    omega
  apply PaidModulus.coprime (supports f) hpr (by omega) hn
  · intro hn
    obtain ⟨h2,_,p,hp,hd⟩ := (mem_pred f).mp hn
    exact f.compatible p hp q hq r hpr h2 hd he
  · exact fun hn => ((mem_succ f).mp hn).2.2.1 hr

set_option maxHeartbeats 600000 in
theorem avoids (hp : p.Prime) (ho : 2 ≠ p) (h5 : 5 ≠ p)
    (h : ∀ q ∈ f.W, ¬p ∣ q-1 ∧ ¬p ∣ q+1) :
    p.Coprime (modulusD f) ∧ p.Coprime (modulus f.S) := by
  constructor
  · apply PaidModulus.coprime (supports f) hp ho h5
    · intro hn
      obtain ⟨_,_,q,hq,hd⟩ := (mem_pred f).mp hn
      exact (h q hq).1 hd
    · intro hn
      obtain ⟨_,_,_,q,hq,hd⟩ := (mem_succ f).mp hn
      exact (h q hq).2 hd
  · apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hu,_,i,hi,hd⟩ := f.carries q hq
    exact (Nat.coprime_primes hp hu).mpr (by rintro rfl; exact (h i hi).2 hd)

set_option maxHeartbeats 600000 in
theorem unit (hp : p ∈ f.W) : p.Coprime (modulusD f) ∧ p.Coprime (modulus f.S) := by
  obtain ⟨h13,hs⟩ := f.signs p hp
  exact avoids f (f.prime p hp) (by omega) (by omega) fun q hq =>
    PaidSeparate.separate (f.prime p hp) hs (f.signs q hq).2
      ((f.interval q hq).1.trans_lt (f.interval p hp).2)

end FiveCycle.PaidFamily
end

/- Upstream section PaidDesign. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PaidModulus FiveCycle.PaidPoint FiveCycle.PaidFamily
open FiveCycle.HitDesign FiveCycle.HitPaid

namespace FiveCycle.PaidDesign

variable {X : ℕ} (f : Family X)

set_option maxHeartbeats 600000 in
noncomputable def rep (i : ℕ) : (ZMod (modulusD f))ˣ :=
  if h : i ∈ f.W then ZMod.unitOfCoprime i (unit f h).1 else 1

set_option maxHeartbeats 600000 in
abbrev support (i : ↥f.W) := PaidFamily.labels f i.val

set_option maxHeartbeats 600000 in
structure Setup (f : Family X) where
  D : ℕ
  z : ℕ
  ρ : ℝ
  η : ℝ
  p : ℕ → ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  width : ∀ i, (support f i).card ≤ D
  prob : ∀ r ∈ f.S, 0 ≤ p r ∧ p r ≤ 1
  small : ∀ r ∈ f.S, 2 * p r ≤ (r : ℝ) ^ (-89 / 100 : ℝ)
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  pop : 93 * Real.log X ≤ 100 * Real.log f.W.card
  hρ : 0 < ρ
  hη : 0 ≤ η
  hi : ∀ r ∈ f.S, p r ≤ η
  feasible : ∀ i, 2*ρ ≤ ∏ r ∈ support f i, p r

variable {f} (s : Setup f)

set_option maxHeartbeats 600000 in
noncomputable def pool : Pool ↥f.W (modulusD f) where
  b := Subtype.val
  inj := Subtype.val_injective
  prime i := f.prime _ i.property
  v := rep f
  S := f.S
  highPrime r hr := (f.carries r hr).1
  disj := by
    intro r hr i h
    subst r
    have hu := (unit f i.property).2
    exact (f.prime _ i.property).coprime_iff_not_dvd.mp hu (Finset.dvd_prod_of_mem id hr)
  I := Finset.univ
  w := support f
  sub _ _ := Finset.inter_subset_right
  D := s.D
  width := s.width
  p := s.p
  prob := s.prob
  small := s.small
  X := X
  z := s.z
  hz := s.hz
  hX := (by decide : 1 < 13).trans_le (supports f).large
  hx i := (Nat.le_succ i.val).trans (f.interval _ i.property).1
  hs := by
    intro r hr
    obtain ⟨_,_,p,hp,hd⟩ := f.carries r hr
    exact ⟨s.hs r hr,(Nat.le_of_dvd (by omega) hd).trans (f.interval p hp).1⟩
  pop := by rw [Fintype.card_coe]; exact s.pop
  ρ := s.ρ
  R := s.ρ * (f.W.card:ℝ) / 8
  η := s.η
  hR := by
    have h := s.hρ
    have hh := Finset.card_pos.mpr f.nonempty
    positivity
  hρ := s.hρ
  rate := by rw [Fintype.card_coe]; exact le_of_eq (by ring)
  hη := s.hη
  hi := s.hi
  feasible i _ := s.feasible i
  K := s.K
  degree := s.degree
  s := s.s
  m := s.m
  qmax := s.qmax

set_option maxHeartbeats 600000 in
theorem paid (F : Finset ↥f.W) (hf : F.Nonempty) (he : ∀ i ∈ F, support f i = ∅) :
    ∃ D : Paid (pool s), D.F = F := by
  obtain ⟨t,ht,ht2,h1,h2⟩ := target (supports f)
  refine ⟨⟨F,hf,t,small (supports f),ht,ht2,?_,?_,?_,?_⟩,rfl⟩
  · intro i
    change (rep f i.val : ZMod (modulusD f)) = i.val
    rw [rep,dif_pos i.property,ZMod.coe_unitOfCoprime]
  · exact fun i => f.signs i.val i.property
  · intro i hi
    have hc := covers f i.property
    change Covers (supports f) i.val (support f i) at hc
    rw [he i hi] at hc
    exact old hc h1 h2
  · exact fun i _ => old (covers f i.property) h1 h2

end FiveCycle.PaidDesign
end

/- Upstream section PoolRestrict. -/
section
open scoped BigOperators Classical
open FiveCycle.PaidFamily FiveCycle.PaidDesign

namespace FiveCycle.PoolRestrict

variable {X r p : ℕ} (f : Family X) {U : Finset ℕ} (hu : U ⊆ f.W)
    (hn : U.Nonempty) (B : Finset ℕ)

set_option maxHeartbeats 600000 in
def keep : Family X where
  W := U
  S := U.biUnion (labels f) \ B
  nonempty := hn
  prime p hp := f.prime p (hu hp)
  signs p hp := f.signs p (hu hp)
  interval p hp := f.interval p (hu hp)
  compatible p hp q hq := f.compatible p (hu hp) q (hu hq)
  carries := by
    intro r hr
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
    obtain ⟨hd,hS⟩ := Finset.mem_inter.mp he
    exact ⟨(f.carries r hS).1,(f.carries r hS).2.1,p,hp,Nat.dvd_of_mem_primeFactors hd⟩
  simple := by
    intro r hr q hq
    obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
    exact f.simple r (Finset.mem_inter.mp he).2 q (hu hq)

set_option maxHeartbeats 600000 in
theorem sub : (keep f hu hn B).S ⊆ f.S := by
  intro r hr
  obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hr).1
  exact (Finset.mem_inter.mp he).2

set_option maxHeartbeats 600000 in
theorem eq (hp : p ∈ U) :
    labels (keep f hu hn B) p = labels f p \ B := by
  ext r
  constructor
  · intro h
    obtain ⟨hr,hs⟩ := Finset.mem_inter.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hr,sub f hu hn B hs⟩,
      (Finset.mem_sdiff.mp hs).2⟩
  · intro h
    obtain ⟨hr,hs⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,hr⟩,hs⟩⟩

set_option maxHeartbeats 600000 in
theorem support_sub (i : ↥U) : support (keep f hu hn B) i ⊆ labels f i.val := by
  change labels (keep f hu hn B) i.val ⊆ labels f i.val
  rw [eq f hu hn B i.property]
  exact Finset.sdiff_subset

set_option maxHeartbeats 600000 in
def paid (f : Family X) := pred f ∪ succ f

set_option maxHeartbeats 600000 in
theorem paid_sub : paid (keep f hu hn B) ⊆ paid f ∪ B := by
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨hl,hr,p,hp,hd⟩ := (mem_pred _).mp h
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      ((mem_pred f).mpr ⟨hl,hr,p,hu hp,hd⟩))
  · obtain ⟨hl,hr,he,p,hp,hd⟩ := (mem_succ _).mp h
    by_cases hB : r ∈ B
    · exact Finset.mem_union_right _ hB
    have hh : r ∉ f.S := by
      intro hS
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,
        Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,hS⟩⟩,hB⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_succ f).mpr ⟨hl,hr,hh,p,hu hp,hd⟩))

set_option maxHeartbeats 600000 in
theorem fixed {F : Finset ℕ} (hF : F ⊆ U) (hp : ∀ i ∈ F, labels f i = B) :
    ∃ F' : Finset ↥(keep f hu hn B).W, F'.card = F.card ∧
      ∀ i ∈ F', support (keep f hu hn B) i = ∅ := by
  let e : ↥F ↪ ↥(keep f hu hn B).W := ⟨fun i => ⟨i.val,hF i.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ↥(keep f hu hn B).W => x.val) h)⟩
  refine ⟨Finset.univ.map e,by rw [Finset.card_map,Finset.card_univ,Fintype.card_coe],?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  change labels (keep f hu hn B) j.val = ∅
  rw [eq f hu hn B (hF j.property),hp _ j.property,Finset.sdiff_self]

end FiveCycle.PoolRestrict
end

/- Upstream section PoolPoint. -/
section
open scoped BigOperators Classical
open FiveCycle.HitPool FiveCycle.PoolCoins

namespace FiveCycle.PoolPoint

variable {ι : Type*} {I : Finset ι} {w : ι → Finset ℕ}
    {a h G ρ : ℝ} {r z : ℕ}

set_option maxHeartbeats 650000 in
theorem point (I : Finset ι) (w : ι → Finset ℕ) (ha : 0 < a) (hh : 1 ≤ h)
    (hr : 0 < r) :
    0 < coin I w a h r ∧ 1 / coin I w a h r ≤ (h^2/a) * r := by
  have hp : 0 < h := by linarith
  have hl : 0 < extra a h r := by unfold extra; positivity
  have he : extra a h r ≤ coin I w a h r :=
    le_add_of_nonneg_left (by unfold main; positivity)
  exact ⟨hl.trans_le he,(one_div_le_one_div_of_le hl he).trans_eq (by unfold extra; field_simp)⟩

set_option maxHeartbeats 650000 in
theorem feasible (I : Finset ι) (w : ι → Finset ℕ) (ha : 0 < a) (i : ι)
    (hr : ∀ r ∈ w i, 0 < r)
    (hh : 2*ρ*(∏ r ∈ w i, (r:ℝ)) ≤ (a/h^2)^(w i).card) :
    2*ρ ≤ ∏ r ∈ w i, coin I w a h r := by
  calc
    _ ≤ ∏ r ∈ w i, extra a h r := by
      unfold extra
      rw [Finset.prod_div_distrib,Finset.prod_const]
      exact (le_div_iff₀ (Finset.prod_pos fun i hi => Nat.cast_pos.mpr (hr i hi))).mpr hh
    _ ≤ _ := Finset.prod_le_prod₀ (fun r _ => by unfold extra; positivity)
      (fun r _ => le_add_of_nonneg_left (by unfold main; positivity))

set_option maxHeartbeats 650000 in
theorem price (hn : 0 < I.card) (ha : 0 < a) (hh : 1 ≤ h) (hr : 0 < r)
    (hg : (links I w r:ℝ) * r ≤ G * I.card) :
    coin I w a h r * r ≤ a*(G+1) := by
  have hm : main I w a r * r ≤ a*G := by
    unfold main
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ a/I.card)).trans_eq (by field_simp)
  have he : extra a h r * r ≤ a := by
    rw [extra,div_mul_cancel₀ _ (by positivity)]
    exact div_le_self ha.le (one_le_pow₀ hh)
  rw [coin,add_mul,mul_add,mul_one]
  exact add_le_add hm he

set_option maxHeartbeats 650000 in
theorem upper (hn : 0 < I.card) (ha : 0 < a) (hh : 1 ≤ h) (hz : 0 < z) (hr : z ≤ r)
    (hg : (links I w r:ℝ) * r ≤ G * I.card)
    (hsmall : 2*(a*(G+1)) ≤ (z:ℝ)^(11/100:ℝ)) :
    coin I w a h r ≤ a*(G+1)/z ∧ 2*coin I w a h r ≤ (r:ℝ)^(-89/100:ℝ) ∧
    coin I w a h r ≤ 1 := by
  have hp := hz.trans_le hr
  have hc := (point I w ha hh hp).1
  have he := price hn ha hh hp hg
  have hx : 2*coin I w a h r ≤ (r:ℝ)^(-89/100:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r)
    rw [← Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0),
      show (-89/100:ℝ)+1 = 11/100 by norm_num,mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans
      (hsmall.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hr) (by norm_num)))
  refine ⟨(le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) hc.le).trans he),hx,?_⟩
  have hl := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp : (1:ℝ) ≤ r)
    (by norm_num : (-89/100:ℝ) ≤ 0)
  linarith

end FiveCycle.PoolPoint
end

/- Upstream section PoolSmoothed. -/
section
open scoped BigOperators Classical
open FiveCycle.PaidFamily FiveCycle.PaidDesign FiveCycle.HitPool FiveCycle.PoolCoins
open FiveCycle.PoolPoint FiveCycle.HitJoint

namespace FiveCycle.PoolSmoothed

variable {X : ℕ} {f : Family X}

set_option maxHeartbeats 650000 in
abbrev all (f : Family X) := (Finset.univ : Finset ↥f.W)

set_option maxHeartbeats 650000 in
theorem number (f : Family X) : (all f).card = f.W.card := Fintype.card_coe _

set_option maxHeartbeats 650000 in
theorem positive (f : Family X) : 0 < (all f).card :=
  (number f).symm ▸ Finset.card_pos.mpr f.nonempty

set_option maxHeartbeats 650000 in
structure Input (f : Family X) where
  D : ℕ
  z : ℕ
  a : ℝ
  h : ℝ
  G : ℝ
  T : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 ≤ G
  hT : 0 < T
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  width : ∀ i, (support f i).card ≤ D
  pop : 93 * Real.log X ≤ 100 * Real.log f.W.card
  freq : ∀ r ∈ f.S, (links (all f) (support f) r:ℝ) * r ≤ G * f.W.card
  small : 2*(a*(G+1)) ≤ (z:ℝ)^(11/100:ℝ)
  product : ∀ i, 2*(T/f.W.card)*(∏ r ∈ support f i, (r:ℝ)) ≤ (a/h^2)^(support f i).card

variable (s : Input f)

set_option maxHeartbeats 650000 in
theorem log_le : 1 ≤ s.h := by
  have hx := (PaidFamily.supports f).large
  exact le_trans (le_add_of_nonneg_right (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ X by omega)))) s.hh

set_option maxHeartbeats 650000 in
theorem point {r : ℕ} (hr : r ∈ f.S) : let p := coin (all f) (support f) s.a s.h r
    0 < p ∧ p ≤ s.a*(s.G+1)/s.z ∧ 2*p ≤ (r:ℝ)^(-89/100:ℝ) ∧ p ≤ 1 :=
  ⟨(PoolPoint.point _ _ s.ha (log_le s) (s.hz.trans_le (s.hs r hr))).1,
    upper (positive f) s.ha (log_le s) s.hz (s.hs r hr)
      (by rw [number]; exact s.freq r hr) s.small⟩

set_option maxHeartbeats 650000 in
noncomputable def setup : Setup f where
  D := s.D
  z := s.z
  ρ := s.T/f.W.card
  η := s.a*(s.G+1)/s.z
  p := coin (all f) (support f) s.a s.h
  K := s.K
  degree := s.degree
  s := s.s
  m := s.m
  qmax := s.qmax
  width := s.width
  prob _ h := ⟨(point s h).1.le,(point s h).2.2.2⟩
  small _ h := (point s h).2.2.1
  hz := s.hz
  hs := s.hs
  pop := s.pop
  hρ := div_pos s.hT (Nat.cast_pos.mpr (Finset.card_pos.mpr f.nonempty))
  hη := div_nonneg (mul_nonneg s.ha.le (by linarith [s.hG])) (Nat.cast_nonneg _)
  hi _ h := (point s h).2.1
  feasible i := PoolPoint.feasible _ _ s.ha i (fun r hr =>
    (f.carries r (Finset.inter_subset_right hr)).1.pos) (s.product i)

set_option maxHeartbeats 650000 in
theorem limits {C : ℝ} (hc : energy (all f) (support f) ≤ C*(f.W.card:ℝ)^2) :
    (∑ r ∈ f.S, (setup s).p r) ≤ s.a*(s.D+1:ℝ) ∧
    PairMoment.cost f.S (setup s).p ≤ (C+2*s.D+1)*s.a^2 := by
  have hx := (supports f).large
  refine bounds (by omega : 0 < X) ?_ s.hh s.ha.le (positive f) (fun i _ => s.width i)
    (fun _ _ => Finset.inter_subset_right) (by rwa [number])
  intro r hr
  obtain ⟨hp,_,q,hq,hd⟩ := f.carries r hr
  exact ⟨hp.one_lt,(Nat.le_of_dvd (by omega) hd).trans (f.interval q hq).1⟩

end FiveCycle.PoolSmoothed
end

/- Upstream section PoolRates. -/
section
open scoped BigOperators Classical
open FiveCycle.PaidFamily FiveCycle.PaidDesign FiveCycle.HitPool FiveCycle.PoolCoins
open FiveCycle.PoolSmoothed FiveCycle.HitJoint FiveCycle.HitCharge

namespace FiveCycle.PoolRates

variable {X V : ℕ} {f : Family X} (s : Input f) {C H : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def charge (a h T H : ℝ) (D : ℕ) :=
  ((D:ℝ)+1)*T + T^2*((D:ℝ)/a + D*(h^2/a)^2*H)

set_option maxHeartbeats 650000 in
theorem upper (h : overlap (all f) (support f) ≤ H*(f.W.card:ℝ)^2) :
    budget (all f) (support f) s.D (s.T/f.W.card) (s.a/f.W.card) (s.h^2/s.a) ≤
      charge s.a s.h s.T H s.D := by
  have hn := Finset.card_pos.mpr f.nonempty
  have hp := s.ha
  unfold budget charge
  rw [number,Nat.cast_add,Nat.cast_one]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (s.D:ℝ)*(s.h^2/s.a)^2)))
    (by positivity : 0 ≤ (s.T/f.W.card)^2))) ?_
  exact le_of_eq (by field_simp)

set_option maxHeartbeats 650000 in
structure Check (s : Input f) (V : ℕ) (C H : ℝ) : Prop where
  energy : PoolCoins.energy (all f) (support f) ≤ C*(f.W.card:ℝ)^2
  overlap : HitPool.overlap (all f) (support f) ≤ H*(f.W.card:ℝ)^2
  large : s.h^2 ≤ s.a
  degree : (s.degree:ℝ)+1 ≤ s.T/8
  pos : 1 < V
  pair : 100*((C+2*s.D+1)*s.a^2) ≤ Real.log V
  count : 4*(s.a*(s.D+1:ℝ)) ≤ (s.K:ℝ)+1
  risk : 10*charge s.a s.h s.T H s.D ≤ (s.T/8)*((s.degree:ℝ)+1)

set_option maxHeartbeats 650000 in
noncomputable def rates (h : Check s V C H) : Rates (pool (setup s)) (s.T/8) V where
  α := s.a/f.W.card
  η := s.h^2/s.a
  t := (s.T/8)*((s.degree:ℝ)+1)
  ha := div_pos s.ha (Nat.cast_pos.mpr (Finset.card_pos.mpr f.nonempty))
  hη := div_nonneg (sq_nonneg _) s.ha.le
  hη' := (div_le_one s.ha).mpr h.large
  hp := by
    intro r _
    change s.a/f.W.card * links (all f) (support f) r ≤ coin (all f) (support f) s.a s.h r
    rw [coin,main,number]
    exact le_add_of_nonneg_right (by have ha := s.ha; unfold extra; positivity)
  hl := by
    intro i _ r hr
    exact (PoolPoint.point _ _ s.ha (log_le s)
      (f.carries r (Finset.inter_subset_right hr)).1.pos).2
  he := div_nonneg s.hT.le (by norm_num)
  ht := by have ht := s.hT; positivity
  hs := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left h.degree (div_nonneg s.hT.le (by norm_num))
  hd := le_rfl
  hV := h.pos
  pair := by
    change PairMoment.cost f.S (setup s).p / Real.log V ≤ 1/100
    rw [div_le_div_iff₀ (Real.log_pos (by exact_mod_cast h.pos)) (by norm_num)]
    linarith only [(limits s h.energy).2,h.pair]
  count := by
    change (∑ r ∈ f.S, (setup s).p r)/((s.K:ℝ)+1) ≤ 1/4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(limits s h.energy).1,h.count]
  risk := by
    change 2*budget (all f) (support f) s.D (s.T/f.W.card) (s.a/f.W.card) (s.h^2/s.a) /
      ((s.T/8)*((s.degree:ℝ)+1)) ≤ 1/5
    have ht := s.hT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [upper s h.overlap,h.risk]

end FiveCycle.PoolRates
end

/- Upstream section PoolPrepare. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PaidDesign FiveCycle.PaidFamily FiveCycle.HitPool
open FiveCycle.PoolCoins FiveCycle.PoolTrim FiveCycle.PoolSmoothed

namespace FiveCycle.PoolPrepare

variable {X t R : ℕ} {f : Family X} {G : ℝ}

set_option maxHeartbeats 750000 in
structure Outcome (f : Family X) (t : ℕ) (G : ℝ) where
  g : Family X
  sub : g.W ⊆ f.W
  size : 3*f.W.card ≤ 4*g.W.card
  high : g.S ⊆ f.S
  pivot : ℕ
  old : pivot ∈ g.W
  paid : PoolRestrict.paid g ⊆ PoolRestrict.paid f ∪ labels f pivot
  support : ∀ i : ↥g.W, PaidDesign.support g i ⊆ labels f i.val
  F : Finset ↥g.W
  count : F.card = t
  empty : ∀ i ∈ F, PaidDesign.support g i = ∅
  freq : ∀ r : ℕ, (links (all g) (PaidDesign.support g) r:ℝ)*r ≤ 2*G*g.W.card
  overlap : HitPool.overlap (all g) (PaidDesign.support g) ≤ weight f.W (labels f)
  energy : PoolCoins.energy (all g) (PaidDesign.support g) ≤ PoolCoins.energy f.W (labels f)

set_option maxHeartbeats 750000 in
theorem prepare (hg : 0 < G) (hc : 4*weight f.W (labels f) ≤ G*(f.W.card:ℝ)^2)
    (ht : 0 < t) (hR : 0 < R) (hn : 4*(t*R) ≤ 3*f.W.card)
    (hr : ∀ i ∈ f.W, modulus (labels f i) ≤ R) :
    Nonempty (Outcome f t G) := by
  have hp (i : ℕ) (_hi : i ∈ f.W) : Primes (labels f i) :=
    fun r h => (f.carries r (Finset.mem_inter.mp h).2).1
  have pos := Finset.card_pos.mpr f.nonempty
  have hw (i) (hi : i ∈ f.W) (r) (he : r ∈ labels f i) := (hp i hi r he).pos
  obtain ⟨U,hu,hs,hfreq⟩ := trim pos hw hg hc
  obtain ⟨F,hF,hcF,i,hi,he⟩ := PoolPrefix.common (labels f)
    (fun j hj => hp j (hu hj)) (fun j hj => hr j (hu hj)) ht hR
    (by omega : t*R ≤ U.card)
  have hU : U.Nonempty := ⟨i,hF hi⟩
  let B := labels f i
  let g := PoolRestrict.keep f hu hU B
  obtain ⟨F',hF',heng⟩ := PoolRestrict.fixed f hu hU B hF he
  have hsup := PoolRestrict.support_sub f hu hU B
  refine ⟨⟨g,hu,hs,PoolRestrict.sub f hu hU B,i,hF hi,PoolRestrict.paid_sub f hu hU B,
    hsup,F',hF'.trans hcF,heng,?_,PoolTransfer.overlap_le hu hsup hw,
    PoolTransfer.energy_le hu hsup⟩⟩
  exact fun r => le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (PoolTransfer.links_le hsup r)) (Nat.cast_nonneg r)) (hfreq r)

end FiveCycle.PoolPrepare
end

/- Upstream section PoolReady. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PaidDesign FiveCycle.PaidFamily FiveCycle.HitPool
open FiveCycle.PoolCoins FiveCycle.PoolTrim FiveCycle.PoolSmoothed FiveCycle.PoolPrepare

namespace FiveCycle.PoolReady

variable {X t : ℕ} {f : Family X} {G : ℝ}

set_option maxHeartbeats 650000 in
structure Data (f : Family X) (G : ℝ) where
  D : ℕ
  z : ℕ
  a : ℝ
  h : ℝ
  T : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  C : ℝ
  V : ℕ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < T
  hz : 0 < z
  hs : ∀ r ∈ f.S, z ≤ r
  width : ∀ i ∈ f.W, (labels f i).card ≤ D
  pop : 93 * Real.log X ≤ 100 * Real.log ((f.W.card:ℝ)/2)
  small : 2*(a*(2*G+1)) ≤ (z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ z
  product : ∀ i ∈ f.W,
    4*(T/f.W.card)*(∏ r ∈ labels f i, (r:ℝ)) ≤ (a/h^2)^(labels f i).card
  energy : PoolCoins.energy f.W (labels f) ≤ C*(f.W.card:ℝ)^2
  hC : 0 ≤ C
  overlap : 4*weight f.W (labels f) ≤ G*(f.W.card:ℝ)^2
  large : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ T/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h T G D ≤ (T/8)*((degree:ℝ)+1)

variable (d : Data f G) (o : Outcome f t G)

set_option maxHeartbeats 650000 in
theorem twice : (f.W.card:ℝ) ≤ 2*(o.g.W.card:ℝ) := by
  have hh := o.size
  exact_mod_cast (show f.W.card ≤ 2*o.g.W.card by omega)

set_option maxHeartbeats 650000 in
theorem squares : (f.W.card:ℝ)^2 ≤ 2*(o.g.W.card:ℝ)^2 := by
  have hh : 3*(f.W.card:ℝ) ≤ 4*(o.g.W.card:ℝ) := by exact_mod_cast o.size
  nlinarith only [pow_le_pow_left₀ (by positivity) hh 2, sq_nonneg (o.g.W.card:ℝ)]

set_option maxHeartbeats 650000 in
noncomputable def input (d : Data f G) (o : Outcome f t G) : Input o.g where
  D := d.D
  z := d.z
  a := d.a
  h := d.h
  G := 2*G
  T := d.T
  K := d.K
  degree := d.degree
  s := d.s
  m := d.m
  qmax := d.qmax
  ha := d.ha
  hh := d.hh
  hG := mul_nonneg (by norm_num) d.hG.le
  hT := d.hT
  hz := d.hz
  hs := fun r hr => d.hs r (o.high hr)
  width := fun i => (Finset.card_le_card (o.support i)).trans (d.width _ (o.sub i.property))
  pop := by
    have hn := Finset.card_pos.mpr f.nonempty
    exact d.pop.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith only [twice o])) (by norm_num))
  freq := fun r _ => o.freq r
  small := d.small
  product := by
    intro i
    have hp := Finset.card_pos.mpr f.nonempty
    have hq := Finset.card_pos.mpr o.g.nonempty
    have hx := (supports f).large
    have hh : 0 < d.h := lt_of_lt_of_le (add_pos_of_pos_of_nonneg zero_lt_one
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))) d.hh
    have hl := div_pos d.ha (sq_pos_of_pos hh)
    have hT := d.hT
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)))
      (PoolTransfer.product (o.support i) hl
        (fun r hr => d.floor.trans (Nat.cast_le.mpr (d.hs r (Finset.mem_inter.mp hr).2)))
        (by positivity) (d.product i.val (o.sub i.property)))
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (twice o) hT.le]

set_option maxHeartbeats 650000 in
theorem check : PoolRates.Check (input d o) d.V (2*d.C) G where
  energy := by
    refine o.energy.trans (d.energy.trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left (squares o) d.hC]
  overlap := by
    refine o.overlap.trans ?_
    nlinarith only [d.overlap,mul_le_mul_of_nonneg_left (squares o) d.hG.le,
      mul_nonneg d.hG.le (sq_nonneg (o.g.W.card:ℝ))]
  large := d.large
  degree := d.degree_bound
  pos := d.pos
  pair := d.pair
  count := d.count
  risk := d.risk

set_option maxHeartbeats 650000 in
noncomputable def rates (d : Data f G) (o : Outcome f t G) :
    HitJoint.Rates (pool (setup (input d o))) (d.T/8) d.V :=
  PoolRates.rates _ (check d o)

set_option maxHeartbeats 650000 in
theorem paid (ht : 0 < t) :
    ∃ D : HitPaid.Paid (pool (setup (input d o))), D.F.card = t := by
  obtain ⟨D,hD⟩ := PaidDesign.paid (setup (input d o)) o.F
    (Finset.card_pos.mp (o.count.symm ▸ ht)) o.empty
  exact ⟨D,(congrArg Finset.card hD).trans o.count⟩

end FiveCycle.PoolReady
end

/- Upstream section PoolSupply. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolClass FiveCycle.PoolSelect FiveCycle.PoolTrim
open FiveCycle.NeighbourFullNeighbours FiveCycle.PaidFamily

namespace FiveCycle.PoolSupply

set_option maxHeartbeats 650000 in
structure Source (X : ℕ) (d : Draw) where
  A : Finset ℕ
  S : Finset ℕ
  prime : Primes d.I
  signs : ∀ i ∈ d.I, 13 < i ∧ Residues i
  interval : ∀ i ∈ d.I, i+1 ≤ X ∧ X < 4*i
  high : ∀ r ∈ S, 3 < r
  simple : ∀ r ∈ S, ∀ i ∈ d.I, ¬r^2 ∣ i+1
  low : ∀ i ∈ d.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ i-1 →
    r ∈ A ∧ r ∈ d.V i ∧ r ∉ S
  other : ∀ i ∈ d.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ i+1 → r ∉ S →
    r ∈ A ∪ d.B ∧ r ∈ d.U i

variable {X : ℕ} {d : Draw} (s : Source X d) {a : Finset ℕ}

set_option maxHeartbeats 650000 in
def w (i : ℕ) := (i+1).primeFactors ∩ s.S

set_option maxHeartbeats 650000 in
theorem sub {d : Draw} (a : Finset ℕ) : hits d a ⊆ d.I :=
  fun _ h => ((PoolClass.mem d).mp h).1

set_option maxHeartbeats 650000 in
noncomputable def family (hn : (hits d a).Nonempty) : Family X where
  W := hits d a
  S := (hits d a).biUnion (w s)
  nonempty := hn
  prime i hi := s.prime i (sub a hi)
  signs i hi := s.signs i (sub a hi)
  interval i hi := s.interval i (sub a hi)
  compatible := by
    intro i hi j hj r hp h2 hl hr
    obtain ⟨_,hv,he⟩ := s.low i (sub a hi) r hp h2 hl
    have hu := (s.other j (sub a hj) r hp h2 hr he).2
    exact Finset.disjoint_left.mp ((PoolClass.mem d).mp hi).2.2 hv
      (((PoolClass.mem d).mp hj).2.1 hu)
  carries := by
    intro r hr
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hp,hS⟩ := Finset.mem_inter.mp he
    exact ⟨Nat.prime_of_mem_primeFactors hp,s.high r hS,i,hi,Nat.dvd_of_mem_primeFactors hp⟩
  simple := by
    intro r hr i hi
    obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp hr
    exact s.simple r (Finset.mem_inter.mp he).2 i (sub a hi)

variable (hn : (hits d a).Nonempty)

set_option maxHeartbeats 650000 in
theorem high : (family s hn).S ⊆ s.S := by
  intro r hr
  obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp hr
  exact (Finset.mem_inter.mp he).2

set_option maxHeartbeats 650000 in
theorem eq {i : ℕ} (hi : i ∈ hits d a) : labels (family s hn) i = w s i := by
  ext r
  constructor
  · intro h
    obtain ⟨hp,hS⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨hp,high s hn hS⟩
  · intro h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,
      Finset.mem_biUnion.mpr ⟨i,hi,h⟩⟩

set_option maxHeartbeats 650000 in
theorem paid : PoolRestrict.paid (family s hn) ⊆ s.A ∪ (d.B ∩ a) := by
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨h2,hp,i,hi,hd⟩ := (mem_pred _).mp h
    exact Finset.mem_union_left _ (s.low i (sub a hi) r hp h2 hd).1
  · obtain ⟨h2,hp,hS,i,hi,hd⟩ := (mem_succ _).mp h
    have hh : r ∉ s.S := fun he => hS (Finset.mem_biUnion.mpr ⟨i,hi,
      Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,he⟩⟩)
    obtain ⟨hAB,hu⟩ := s.other i (sub a hi) r hp h2 hd hh
    rcases Finset.mem_union.mp hAB with ha|hb
    · exact Finset.mem_union_left _ ha
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,
      ((PoolClass.mem d).mp hi).2.1 hu⟩)

set_option maxHeartbeats 650000 in
theorem pair :
    weight (family s hn).W (labels (family s hn)) = weight (hits d a) (w s) ∧
    PoolCoins.energy (family s hn).W (labels (family s hn)) =
      PoolCoins.energy (hits d a) (w s) := by
  constructor
  · unfold weight row common
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [eq s hn hi,eq s hn hj]
  · unfold PoolCoins.energy
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [eq s hn hi,eq s hn hj]

end FiveCycle.PoolSupply
end

/- Upstream section PoolPrivate. -/
section
open scoped BigOperators Classical
open FiveCycle.PoolSigns FiveCycle.PoolClass

namespace FiveCycle.PoolPrivate

set_option maxHeartbeats 650000 in
structure Base where
  I : Finset ℕ
  M : Finset ℕ
  B : Finset ℕ
  U : ℕ → Finset ℕ
  V : ℕ → Finset ℕ
  p : ℕ → ℝ
  ρ : ℝ
  pos : 0 < ρ
  nonempty : I.Nonempty
  hb : B ⊆ M
  hu : ∀ i ∈ I, U i ⊆ M
  hv : ∀ i ∈ I, V i ⊆ M
  hd : ∀ i ∈ I, Disjoint (V i) (U i)
  hp : ∀ r ∈ M, 0 ≤ p r ∧ p r ≤ 1
  hm : ∀ i ∈ I, ρ ≤ mass p (U i) (V i)

variable (b : Base) {r i j : ℕ}

set_option maxHeartbeats 650000 in
def key (i : ℕ) := b.M.sup id + 1 + i

set_option maxHeartbeats 650000 in
theorem fresh (i : ℕ) : key b i ∉ b.M := by
  intro h
  have hh : key b i ≤ b.M.sup id := Finset.le_sup (f := id) h
  unfold key at hh
  omega

set_option maxHeartbeats 650000 in
noncomputable def coin (r : ℕ) :=
  if r ∈ b.M then b.p r else
    let i := r - (b.M.sup id+1)
    b.ρ / mass b.p (b.U i) (b.V i)

set_option maxHeartbeats 650000 in
theorem old (hr : r ∈ b.M) : coin b r = b.p r := if_pos hr

set_option maxHeartbeats 650000 in
theorem own (i : ℕ) : coin b (key b i) = b.ρ / mass b.p (b.U i) (b.V i) := by
  rw [coin,if_neg (fresh b i)]
  simp [key]

set_option maxHeartbeats 650000 in
theorem same {A C : Finset ℕ} (ha : A ⊆ b.M) (hc : C ⊆ b.M) :
    mass (coin b) A C = mass b.p A C := by
  unfold mass
  congr 1
  · exact Finset.prod_congr rfl fun r hr => old b (ha hr)
  · exact Finset.prod_congr rfl fun r hr => congrArg (fun x => 1-x) (old b (hc hr))

set_option maxHeartbeats 650000 in
noncomputable def draw (b : Base) : Draw where
  I := b.I
  M := b.M ∪ b.I.image (key b)
  B := b.B
  U i := insert (key b i) (b.U i)
  V := b.V
  p := coin b
  ρ := b.ρ
  pos := b.pos
  nonempty := b.nonempty
  hb := b.hb.trans Finset.subset_union_left
  hu i hi := Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
    ((b.hu i hi).trans Finset.subset_union_left)
  hv i hi := (b.hv i hi).trans Finset.subset_union_left
  hd i hi := Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_mono (b.hv i hi) (fresh b i),b.hd i hi⟩
  hp := by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · rw [old b h]
      exact b.hp r h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have hpos := b.pos.trans_le (b.hm i hi)
    rw [own]
    exact ⟨div_nonneg b.pos.le hpos.le,(div_le_one hpos).mpr (b.hm i hi)⟩
  hm := by
    intro i hi
    have hh := b.pos.trans_le (b.hm i hi)
    change mass (coin b) (insert (key b i) (b.U i)) (b.V i) = b.ρ
    rw [mass,Finset.prod_insert (Finset.notMem_mono (b.hu i hi) (fresh b i)),mul_assoc]
    change coin b (key b i) * mass (coin b) (b.U i) (b.V i) = b.ρ
    rw [same b (b.hu i hi) (b.hv i hi),own,div_mul_cancel₀ _ hh.ne']

set_option maxHeartbeats 650000 in
theorem diag (hi : i ∈ b.I) : shared (draw b) i i = b.ρ := by
  rw [shared,Finset.inter_self,Finset.inter_self]
  exact (draw b).hm i hi

set_option maxHeartbeats 650000 in
theorem off (hi : i ∈ b.I) (hj : j ∈ b.I) (hij : i ≠ j) :
    shared (draw b) i j = mass b.p (b.U i ∩ b.U j) (b.V i ∩ b.V j) := by
  have he : (draw b).U i ∩ (draw b).U j = b.U i ∩ b.U j := by
    ext r
    change r ∈ insert (key b i) (b.U i) ∩ insert (key b j) (b.U j) ↔ _
    by_cases hr : r ∈ b.M
    · have h1 : r ≠ key b i := fun e => fresh b i (e ▸ hr)
      have h2 : r ≠ key b j := fun e => fresh b j (e ▸ hr)
      simp [h1,h2]
    have h1 := Finset.notMem_mono (b.hu i hi) hr
    have h2 := Finset.notMem_mono (b.hu j hj) hr
    have hk : key b i ≠ key b j := fun h => hij (Nat.add_left_cancel h)
    simp only [Finset.mem_inter,Finset.mem_insert,h1,h2,or_false,false_and]
    exact iff_false_intro fun h => hk (h.1.symm.trans h.2)
  rw [shared,he]
  exact same b (Finset.inter_subset_left.trans (b.hu i hi))
    (Finset.inter_subset_left.trans (b.hv i hi))

set_option maxHeartbeats 650000 in
theorem middle (i : ℕ) :
    (((draw b).B ∩ (draw b).U i).card:ℝ) + (∑ r ∈ (draw b).B, (draw b).p r) =
    ((b.B ∩ b.U i).card:ℝ) + ∑ r ∈ b.B, b.p r := by
  have he : (draw b).B ∩ (draw b).U i = b.B ∩ b.U i := by
    ext r
    change r ∈ b.B ∩ insert (key b i) (b.U i) ↔ _
    by_cases hr : r ∈ b.B
    · have hk : r ≠ key b i := fun e => fresh b i (e ▸ b.hb hr)
      simp [hk]
    simp [hr]
  rw [he]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun r hr => old b (b.hb hr))

end FiveCycle.PoolPrivate
end

/- Upstream section PoolExpand. -/
section
open scoped BigOperators Classical
open FiveCycle.PoolSigns FiveCycle.PoolClass FiveCycle.PoolPrivate

namespace FiveCycle.PoolExpand

variable (b : Base) {i j : ℕ}

set_option maxHeartbeats 600000 in
def labels (i : ℕ) := b.U i ∪ b.V i
set_option maxHeartbeats 600000 in
def agree (i j : ℕ) := (b.U i ∩ b.U j) ∪ (b.V i ∩ b.V j)
set_option maxHeartbeats 600000 in
noncomputable def fee (p : ℕ → ℝ) (r : ℕ) := (p r)⁻¹ - 1
set_option maxHeartbeats 600000 in
noncomputable def rate (p : ℕ → ℝ) (F : Finset ℕ) := ∏ r ∈ F, fee p r

set_option maxHeartbeats 600000 in
theorem sub (i j : ℕ) : agree b i j ⊆ labels b i :=
  Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left

set_option maxHeartbeats 600000 in
theorem swap (i j : ℕ) : agree b i j = agree b j i := by
  unfold agree
  rw [Finset.inter_comm (b.U i),Finset.inter_comm (b.V i)]

set_option maxHeartbeats 600000 in
structure Fair (b : Base) : Prop where
  pos : ∀ r ∈ b.M, 0 < b.p r
  half : ∀ i ∈ b.I, ∀ r ∈ b.V i, 1-b.p r = b.p r

set_option maxHeartbeats 600000 in
theorem nonneg (h : Fair b) {F : Finset ℕ} (hF : F ⊆ b.M) : 0 ≤ rate b.p F := by
  refine Finset.prod_nonneg fun r hr => sub_nonneg.mpr ?_
  rw [← one_div]
  exact (one_le_div (h.pos r (hF hr))).mpr (b.hp r (hF hr)).2

set_option maxHeartbeats 600000 in
theorem expand (h : Fair b) (hi : i ∈ b.I) (hj : j ∈ b.I) (hne : i ≠ j) :
    (shared (draw b) i j)⁻¹ = ∑ F ∈ (agree b i j).powerset, rate b.p F := by
  have he : shared (draw b) i j = ∏ r ∈ agree b i j, b.p r := by
    have hd : Disjoint (b.U i ∩ b.U j) (b.V i ∩ b.V j) :=
      (b.hd i hi).symm.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [off b hi hj hne,mass,agree,Finset.prod_union hd]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun r hr =>
      h.half i hi r (Finset.mem_inter.mp hr).1)
  rw [he,← Finset.prod_inv_distrib]
  calc
    _ = ∏ r ∈ agree b i j, (fee b.p r + 1) :=
      Finset.prod_congr rfl fun _ _ => (sub_add_cancel _ _).symm
    _ = _ := by simp only [Finset.prod_add,Finset.prod_const_one,mul_one,rate]

set_option maxHeartbeats 600000 in
def matchesAt (i : ℕ) (F : Finset ℕ) :=
  (b.I.erase i).filter fun j => F ⊆ agree b i j

set_option maxHeartbeats 600000 in
theorem row (h : Fair b) (hi : i ∈ b.I) (g : ℕ → ℝ) :
    (∑ j ∈ b.I, g j / shared (draw b) i j) = g i / b.ρ +
      ∑ F ∈ (labels b i).powerset, rate b.p F * ∑ j ∈ matchesAt b i F, g j := by
  rw [← Finset.add_sum_erase _ _ hi,diag b hi]
  congr 1
  simp only [matchesAt,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm (s := (labels b i).powerset)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : (labels b i).powerset.filter (fun F => F ⊆ agree b i j) =
      (agree b i j).powerset := by
    ext F
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact and_iff_right_of_imp fun hh => hh.trans (sub b i j)
  rw [div_eq_mul_inv,expand b h hi (Finset.mem_of_mem_erase hj)
    (Finset.mem_erase.mp hj).1.symm,mul_comm,Finset.sum_mul,← he,Finset.sum_filter]
  exact Finset.sum_congr rfl fun F _ => by by_cases hx : F ⊆ agree b i j <;> simp [hx]

end FiveCycle.PoolExpand
end

/- Upstream section PoolProgression. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.PoolProgression

theorem count {I : Finset ℕ} {i X m : ℕ} (hm : 0 < m) (hi : i ≤ X)
    (h : ∀ j ∈ I, j ≠ i ∧ j ≤ X ∧ Nat.ModEq m j i) :
    I.card * m ≤ X := by
  have hiI : i ∉ I := fun hiI => (h i hiI).1 rfl
  have hAll (j : ℕ) (hj : j ∈ insert i I) : j ≤ X ∧ Nat.ModEq m j i := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨hi,Nat.ModEq.refl _⟩
    · exact (h j hj).2
  have hCard : (insert i I).card ≤ (Finset.range (X/m+1)).card := by
    apply Finset.card_le_card_of_injOn (fun j => j/m)
    · intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hAll j hj).1))
    · intro j hj k hk he
      exact (Nat.modEq_iff_eq_of_div_eq he).mp ((hAll j hj).2.trans (hAll k hk).2.symm)
  rw [Finset.card_insert_of_notMem hiI, Finset.card_range] at hCard
  exact (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_succ_le_succ hCard)

private theorem modEq_modulus {S : Finset ℕ} {i j : ℕ} (hp : Primes S)
    (h : ∀ r ∈ S, Nat.ModEq r j i) : Nat.ModEq (modulus S) j i := by
  induction S using Finset.induction_on with
  | empty => simpa [modulus] using (@Nat.modEq_one j i)
  | @insert p S hps ih =>
    have hp' : p.Prime := hp p (Finset.mem_insert_self _ _)
    have hS : Primes S := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus S) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp' (hS q hq)).mpr (fun he => hps (he.symm ▸ hq))
    change Nat.ModEq (∏ q ∈ insert p S, q) j i
    rw [Finset.prod_insert hps]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨h p (Finset.mem_insert_self _ _), ih hS (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

theorem crt {F H : Finset ℕ} {i j : ℕ} (hf : MasterCrt.Primes F) (hh : MasterCrt.Primes H)
    (hd : Disjoint F H) (h : ∀ r ∈ F ∪ H, Nat.ModEq r j i) :
    Nat.ModEq (MasterCrt.modulus F * MasterCrt.modulus H) j i := by
  have hUnion : Primes (F ∪ H) := fun p hp =>
    (Finset.mem_union.mp hp).elim (hf p) (hh p)
  have he : modulus (F ∪ H) = modulus F * modulus H := Finset.prod_union hd
  rw [← he]
  exact modEq_modulus hUnion h

end FiveCycle.PoolProgression
end

/- Upstream section PoolResidue. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolTrim

namespace FiveCycle.PoolResidue

variable {X i j : ℕ} {F H : Finset ℕ} {b : Base} {w : ℕ → Finset ℕ}

set_option maxHeartbeats 650000 in
structure Data (b : Base) (w : ℕ → Finset ℕ) (X : ℕ) : Prop where
  fair : Fair b
  cap : ∀ i ∈ b.I, i ≤ X
  prime : Primes b.M
  high : ∀ i ∈ b.I, Primes (w i)
  split : ∀ i ∈ b.I, Disjoint b.M (w i)
  localLow : ∀ i ∈ b.I, ∀ j ∈ b.I, ∀ r ∈ agree b i j, Nat.ModEq r j i
  localHigh : ∀ i ∈ b.I, ∀ j ∈ b.I, ∀ r ∈ w i ∩ w j, Nat.ModEq r j i

set_option maxHeartbeats 650000 in
def others (b : Base) (w : ℕ → Finset ℕ) (i : ℕ) (F H : Finset ℕ) :=
  (matchesAt b i F).filter fun j => H ⊆ w j

set_option maxHeartbeats 650000 in
theorem small (hi : i ∈ b.I) : labels b i ⊆ b.M :=
  Finset.union_subset (b.hu i hi) (b.hv i hi)

set_option maxHeartbeats 650000 in
theorem pos (h : Primes F) : 0 < modulus F :=
  Finset.prod_pos fun _ hr => (h _ hr).pos

variable (s : Data b w X)
include s

set_option maxHeartbeats 650000 in
theorem count (hi : i ∈ b.I) (hf : F ⊆ labels b i) (hh : H ⊆ w i) :
    (others b w i F H).card * (modulus F * modulus H) ≤ X := by
  have ha := hf.trans (small hi)
  have hp : Primes F := fun _ h => s.prime _ (ha h)
  have hq : Primes H := fun _ h => s.high i hi _ (hh h)
  refine PoolProgression.count (Nat.mul_pos (pos hp) (pos hq)) (s.cap i hi) ?_
  intro j hj
  obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hj
  obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hl
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp ht
  refine ⟨hne,s.cap j hj',PoolProgression.crt hp hq ((s.split i hi).mono ha hh) ?_⟩
  intro r h
  rcases Finset.mem_union.mp h with h|h
  · exact s.localLow i hi j hj' r (hu h)
  exact s.localHigh i hi j hj' r (Finset.mem_inter.mpr ⟨hh h,hr h⟩)

set_option maxHeartbeats 650000 in
theorem price (hi : i ∈ b.I) (hf : F ⊆ labels b i) (hh : H ⊆ w i) :
    (others b w i F H).card * (modulus H:ℝ) ≤ (X:ℝ) / modulus F := by
  have hp := pos (F := F) (fun _ h => s.prime _ (small hi (hf h)))
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (modulus H:ℝ)]
  exact_mod_cast count s hi hf hh

set_option maxHeartbeats 650000 in
theorem plain (hi : i ∈ b.I) (hf : F ⊆ labels b i) :
    ((matchesAt b i F).card:ℝ) ≤ (X:ℝ) / modulus F := by
  simpa [others,modulus] using price s hi hf (Finset.empty_subset _)

set_option maxHeartbeats 650000 in
theorem weighted (hi : i ∈ b.I) (hf : F ⊆ labels b i) :
    ∑ j ∈ matchesAt b i F, common w i j ≤
      (2:ℝ)^(w i).card * ((X:ℝ) / modulus F) := by
  let f (H : Finset ℕ) (j : ℕ) := if H ⊆ w j then (modulus H:ℝ) else 0
  calc
    _ ≤ ∑ j ∈ matchesAt b i F, ∑ H ∈ (w i).powerset, f H j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he : common w i j = f (w i ∩ w j) j := by
        simp [common,f,Finset.inter_subset_right,modulus]
      rw [he]
      exact Finset.single_le_sum (f := fun H => f H j)
        (fun H _ => ite_nonneg (Nat.cast_nonneg _) le_rfl)
        (Finset.mem_powerset.mpr Finset.inter_subset_left)
    _ = ∑ H ∈ (w i).powerset, (others b w i F H).card * (modulus H:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H _ => ?_
      simp only [f,← Finset.sum_filter,others,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ _H ∈ (w i).powerset, (X:ℝ) / modulus F :=
      Finset.sum_le_sum fun _ h => price s hi hf (Finset.mem_powerset.mp h)
    _ = _ := by simp [Finset.sum_const]

end FiveCycle.PoolResidue
end

/- Upstream section PoolWeighted. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PoolExpand FiveCycle.PoolClass FiveCycle.PoolResidue

namespace FiveCycle.PoolWeighted

variable {X i D R : ℕ} {b : Base} {w : ℕ → Finset ℕ} {H : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def harmonic (b : Base) (i : ℕ) :=
  ∑ F ∈ (labels b i).powerset, rate b.p F / (modulus F:ℝ)

set_option maxHeartbeats 650000 in
theorem bound (s : Data b w X) (hi : i ∈ b.I) :
    (∑ j ∈ b.I, PoolTrim.common w i j / shared (draw b) i j) ≤
      modulus (w i) / b.ρ + (2:ℝ)^(w i).card * X * harmonic b i := by
  rw [row b s.fair hi]
  have he : PoolTrim.common w i i = (modulus (w i):ℝ) := by
    simp [PoolTrim.common,modulus]
  rw [he,harmonic,Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun F hF => ?_)
  have hf := Finset.mem_powerset.mp hF
  exact (mul_le_mul_of_nonneg_left (weighted s hi hf)
    (nonneg b s.fair (hf.trans (small hi)))).trans_eq (by ring)

set_option maxHeartbeats 650000 in
theorem price_bound (s : Data b w X) (hH : 0 ≤ H)
    (hc : ∀ i ∈ b.I, (w i).card ≤ D)
    (hr : ∀ i ∈ b.I, modulus (w i) ≤ R)
    (hh : ∀ i ∈ b.I, harmonic b i ≤ H) :
    cost (draw b) (PoolTrim.common w) ≤
      (b.I.card:ℝ) * ((R:ℝ)/b.ρ + (2:ℝ)^D * X * H) := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => (bound s hi).trans (add_le_add
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr i hi)) b.pos.le) ?_)
  refine (mul_le_mul_of_nonneg_left (hh i hi) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (hc i hi)) (Nat.cast_nonneg _)) hH

end FiveCycle.PoolWeighted
end
