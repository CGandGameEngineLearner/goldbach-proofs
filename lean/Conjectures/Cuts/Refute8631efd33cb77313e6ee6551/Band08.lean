import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band08A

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


/- Upstream section MixCount. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.LocalPrescription FiveCycle.NeighbourSupport

namespace FiveCycle.MixCount

private theorem local_card_kernel (p : ℕ) (hp : p.Prime) (m : ℕ) :
    Nat.card {x : WordPower.C p // x ^ m = 1} ≤ Nat.gcd (p - 1) m := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsCyclic (WordPower.C p) := LocalVector.cyclic ((ZMod p)ˣ)
  let d := Nat.gcd (p - 1) m
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m (Nat.sub_pos_of_lt hp.one_lt)
  have he (x : WordPower.C p) : x ^ m = 1 ↔ x ^ d = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
    have hn : orderOf x ∣ p - 1 := by
      simpa only [WordPower.card p hp] using orderOf_dvd_natCard x
    exact ⟨Nat.dvd_gcd hn, fun h => h.trans (Nat.gcd_dvd_right _ _)⟩
  letI : Fintype {x : WordPower.C p // x ^ d = 1} := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hd

variable {T : Finset ℕ}

theorem card_power_kernel (hT : Primes T) (m : ℕ) :
    Nat.card {ν : NeighbourClass.Char (modulus T) // ν ^ m = 1} ≤
      ∏ p ∈ T, Nat.gcd (p - 1) m := by
  let f (ν : {ν : NeighbourClass.Char (modulus T) // ν ^ m = 1}) (p : T) :
      {x : WordPower.C p.val // x ^ m = 1} :=
    ⟨localChar (split hT).symm p ν.val, by rw [← map_pow, ν.property, map_one]⟩
  have hf : Function.Injective f := by
    intro ν μ h
    apply Subtype.ext
    apply LocalVector.injective (split hT).symm
    funext p
    exact congrArg Subtype.val (congrFun h p)
  calc
    _ ≤ Nat.card (∀ p : T, {x : WordPower.C p.val // x ^ m = 1}) :=
      Nat.card_le_card_of_injective f hf
    _ = ∏ p : T, Nat.card {x : WordPower.C p.val // x ^ m = 1} := Nat.card_pi
    _ ≤ ∏ p : T, Nat.gcd (p.val - 1) m :=
      Finset.prod_le_prod' fun p _ => local_card_kernel p.val (hT _ p.property) m
    _ = _ := Finset.prod_coe_sort T (fun p => Nat.gcd (p - 1) m)

theorem card_power_fiber (hT : Primes T) (m : ℕ) (μ : NeighbourClass.Char (modulus T)) :
    Nat.card {ν : NeighbourClass.Char (modulus T) // ν ^ m = μ} ≤
      ∏ p ∈ T, Nat.gcd (p - 1) m := by
  by_cases he : Nonempty {ν : NeighbourClass.Char (modulus T) // ν ^ m = μ}
  · obtain ⟨ν, hν⟩ := he.some
    let f (x : {ν : NeighbourClass.Char (modulus T) // ν ^ m = μ}) :
        {ν : NeighbourClass.Char (modulus T) // ν ^ m = 1} :=
      ⟨x.val / ν, by rw [div_pow x.val ν m, x.property, hν, div_self']⟩
    refine (Nat.card_le_card_of_injective f ?_).trans (card_power_kernel hT m)
    intro x y h
    apply Subtype.ext
    exact div_left_inj.mp (congrArg Subtype.val h)
  · letI : IsEmpty {ν : NeighbourClass.Char (modulus T) // ν ^ m = μ} :=
      not_nonempty_iff.mp he
    simp

theorem count (hT : Primes T) (S : Finset (NeighbourClass.Char (modulus T))) (L : ℕ)
    (h : ∀ ν ∈ S, mass (split hT).symm ν ≤ L) :
    S.card ≤ L ^ 3 * 2 ^ T.card := by
  letI : ∀ p : T, Fintype ((ZMod p.val)ˣ) := fun _ => Fintype.ofFinite _
  letI : ∀ p : T, IsCyclic ((ZMod p.val)ˣ) := fun p => by
    letI : Fact p.val.Prime := ⟨hT _ p.property⟩
    infer_instance
  have hb : ∀ ν ∈ S, (mass (split hT).symm ν : ℝ) ≤ (L : ℝ) :=
    fun ν hν => Nat.cast_le.mpr (h ν hν)
  have hCount := LocalVector.count (split hT).symm S (Nat.cast_nonneg L) hb
  rw [Fintype.card_coe] at hCount
  exact_mod_cast hCount

theorem count_power (hT : Primes T) (S : Finset (NeighbourClass.Char (modulus T))) (m L : ℕ)
    (h : ∀ ν ∈ S, mass (split hT).symm (ν ^ m) ≤ L) :
    S.card ≤ L ^ 3 * 2 ^ T.card * (∏ p ∈ T, Nat.gcd (p - 1) m) := by
  let f (ν : NeighbourClass.Char (modulus T)) := ν ^ m
  have hImage : (S.image f).card ≤ L ^ 3 * 2 ^ T.card := by
    apply count hT _ L
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
    exact h ν hν
  have hFiber (μ : NeighbourClass.Char (modulus T)) :
      (S.filter fun ν => f ν = μ).card ≤ ∏ p ∈ T, Nat.gcd (p - 1) m := by
    let g (ν : ↥(S.filter fun ν => f ν = μ)) :
        {ν : NeighbourClass.Char (modulus T) // ν ^ m = μ} :=
      ⟨ν.val, (Finset.mem_filter.mp ν.property).2⟩
    have hg : Function.Injective g := by
      intro x y ht
      apply Subtype.ext
      exact congrArg (fun u : {ν : NeighbourClass.Char (modulus T) // ν ^ m = μ} => u.val) ht
    have hCard := (Nat.card_le_card_of_injective g hg).trans (card_power_fiber hT m μ)
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hCard
  calc
    _ = ∑ μ ∈ S.image f, (S.filter fun ν => f ν = μ).card := Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _μ ∈ S.image f, ∏ p ∈ T, Nat.gcd (p - 1) m :=
      Finset.sum_le_sum fun μ _ => hFiber μ
    _ = (S.image f).card * (∏ p ∈ T, Nat.gcd (p - 1) m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hImage

end FiveCycle.MixCount
end

/- Upstream section MixTest. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.TestSpectrum FiveCycle.WordRange
open FiveCycle.NeighbourSupport FiveCycle.MasterRecord
open FiveCycle.MasterAverage FiveCycle.JointBernoulli FiveCycle.MixPair

namespace FiveCycle.MixTest

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d} {a : Finset β}
    {R : ℕ → ℕ} (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    {L H J j : ℕ}

set_option maxHeartbeats 550000 in
noncomputable def words (c : Cut P a) (L H J j : ℕ) :=
  Finset.univ.filter fun ν : Ch (modulus c.T) =>
    mass (split c.hT).symm ν ≤ H ∧
      (j < J → mass (split c.hT).symm (ν ^ j) ≤ L)

set_option maxHeartbeats 550000 in
noncomputable def names (c : Cut P a) (L H J j : ℕ) :=
  (Finset.univ : Finset (Ch d)) ×ˢ words c L H J j

set_option maxHeartbeats 550000 in
noncomputable def size (c : Cut P a) (L H J j : ℕ) :=
  Fintype.card (Ch d) *
    (if j < J then min (H^3 * 2^c.T.card)
      (L^3 * 2^c.T.card * ∏ p ∈ c.T, Nat.gcd (p-1) j)
    else H^3 * 2^c.T.card)

set_option maxHeartbeats 550000 in
theorem names_le (c : Cut P a) (L H J j : ℕ) :
    (names c L H J j).card ≤ size c L H J j := by
  rw [names,size,Finset.card_product,Finset.card_univ]
  apply Nat.mul_le_mul_left
  have hh := MixCount.count c.hT (words c L H J j) H fun _ h => (Finset.mem_filter.mp h).2.1
  split
  · next hj => exact le_min hh (MixCount.count_power c.hT _ j L
      (fun _ h => (Finset.mem_filter.mp h).2.2 hj))
  · exact hh

set_option maxHeartbeats 550000 in
def eligible (c : Cut P a) (ε : ℝ) (J j : ℕ) (v : Ch d × Ch (modulus c.T)) (b : ℕ) :=
  ∃ χ : Ch (R b), χ ∈ bucket R J j b ∧
    (∑ i ∈ c.C.image P.b, ‖1 - v.1 (Additive.ofMul (P.v i)) * v.2 (Additive.ofMul (c.y i)) *
      χ (Additive.ofMul (r b i))‖ ^ 2) < ε

set_option maxHeartbeats 550000 in
theorem member (c : Cut P a) (hg : WordGap.gap P L H a)
    {ε : ℝ} (he : 0 ≤ ε) (hs : (J : ℝ)^2 * ε ≤ c.δ)
    (v : Ch d × Ch (modulus c.T)) (b : ℕ) (hv : eligible r c ε J j v b)
    (hh : mass (split c.hT).symm v.2 ≤ H) :
    v ∈ names c L H J j := by
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hh,?_⟩⟩
  intro hj
  obtain ⟨χ,hχ,hclose⟩ := hv
  have hm : min (orderOf χ) J = j := (Finset.mem_filter.mp hχ).2
  have ho : orderOf χ = j := by omega
  have hs' : (j : ℝ)^2 * ε ≤ c.δ := by
    refine le_trans ?_ hs
    gcongr
  letI : ∀ i : c.T, Fintype (ZMod i.val)ˣ := fun _ => Fintype.ofFinite _
  exact MixFibre.power_gap (split c.hT).symm _ _ _ (r b) (hg c) _ _ χ ho hs' hh hclose

set_option maxHeartbeats 550000 in
def regular (P : Population ι l d) (T : Finset ℕ) (J j : ℕ)
    (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ b ∈ T, ∀ b' ∈ T, (b,b') ∉ D →
    ∀ χ ∈ bucket R J j b, ∀ μ ∈ bucket R J j b', means P (ratio r χ μ) j

set_option maxHeartbeats 550000 in
theorem cross (c : Cut P a) {ε : ℝ} (he : ε ≤ c.δ)
    {T : Finset ℕ} {D : Finset (ℕ × ℕ)} (reg : regular r P T J j D)
    (v : Ch d × Ch (modulus c.T)) (b : ℕ) (hb : b ∈ T) (h : eligible r c ε J j v b)
    (b' : ℕ) (hb' : b' ∈ T) (h' : eligible r c ε J j v b') :
    (b,b') ∈ D ∪ pairs P r T J j a := by
  by_cases hd : (b,b') ∈ D
  · exact Finset.mem_union_left _ hd
  obtain ⟨χ,hχ,hx⟩ := h
  obtain ⟨μ,hμ,hy⟩ := h'
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hb,hb'⟩,χ,hχ,μ,hμ,reg b hb b' hb' hd χ hχ μ hμ,c,?_⟩)
  have hh := MixFibre.pair (c.C.image P.b)
    (fun i => v.1 (Additive.ofMul (P.v i)) * v.2 (Additive.ofMul (c.y i)))
    (fun i => χ (Additive.ofMul (r b i))) (fun i => μ (Additive.ofMul (r b' i)))
    (fun i => by rw [norm_mul,AddChar.norm_apply,AddChar.norm_apply,one_mul])
    (fun i => μ.norm_apply _) hx hy
  exact hh.le.trans (mul_le_mul_of_nonneg_left he (by norm_num))

set_option maxHeartbeats 550000 in
def test (c : Cut P a) (T : Finset ℕ) (m H z : ℕ) (ε : ℝ) :=
  ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ b ∈ T, b ∉ Z →
    ∀ (ψ : Ch d) (ν : Ch (modulus c.T)) (χ : Ch (R b)),
    (∑ i ∈ c.C.image P.b, ‖1 - ψ (Additive.ofMul (P.v i)) * ν (Additive.ofMul (c.y i)) *
      χ (Additive.ofMul (r b i))‖ ^ 2) < ε → m < orderOf χ → H < mass (split c.hT).symm ν

set_option maxHeartbeats 550000 in
theorem of_pairs (c : Cut P a) (hg : WordGap.gap P L H a)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ c.δ) (hs : (J : ℝ)^2 * ε ≤ c.δ)
    {T : Finset ℕ} {D : Finset (ℕ × ℕ)} {m z : ℕ} (hm : m < J)
    (reg : ∀ j ∈ Finset.Ioc m J, regular r P T J j D)
    (t : ℕ → ℝ)
    (hp : ∀ j ∈ Finset.Ioc m J, ((pairs P r T J j a).card : ℝ) ≤ t j)
    (hcost : (∑ j ∈ Finset.Ioc m J,
      (size c L H J j : ℝ) * Real.sqrt (D.card + t j)) ≤ z) :
    test r c T m H z ε := by
  have sq (j) (hj : j ∈ Finset.Ioc m J) :
      ((D ∪ pairs P r T J j a).card : ℝ) ≤ (Real.sqrt (D.card + t j))^2 := by
    have ht := (Nat.cast_nonneg _).trans (hp j hj)
    rw [Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) ht)]
    have hu : ((D ∪ pairs P r T J j a).card : ℝ) ≤ D.card + ((pairs P r T J j a).card : ℝ) :=
      by exact_mod_cast Finset.card_union_le D (pairs P r T J j a)
    exact hu.trans (add_le_add le_rfl (hp j hj))
  obtain ⟨Z,hZ,hout⟩ := MixFibre.layers T (Finset.Ioc m J) (names c L H J)
    (eligible r c ε J) (fun j => D ∪ pairs P r T J j a)
    (fun j => Real.sqrt (D.card + t j)) (fun j => (size c L H J j : ℝ))
    (fun j _ => Nat.cast_le.mpr (names_le _ _ _ _ _)) (fun _ _ => Real.sqrt_nonneg _) sq
    (fun j hj v _ => cross r c he' (reg j hj) v)
  refine ⟨Z,Nat.cast_le.mp (hZ.trans hcost),?_⟩
  intro b hb hnb ψ ν χ hnear ho
  by_contra! hsmall
  let j := min (orderOf χ) J
  have hj : j ∈ Finset.Ioc m J := Finset.mem_Ioc.mpr ⟨lt_min ho hm,min_le_right _ _⟩
  have hel : eligible r c ε J j (ψ,ν) b :=
    ⟨χ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hnear⟩
  exact hout b hb hnb j hj (ψ,ν) (member r c hg he hs _ b hel hsmall) hel

end FiveCycle.MixTest
end

/- Upstream section WordProject. -/
section
open scoped BigOperators Classical
open FiveCycle.TestSpectrum FiveCycle.WordLabels
open FiveCycle.MasterAverage FiveCycle.MasterBernoulli FiveCycle.JointBernoulli

namespace FiveCycle.WordProject

variable {α β : Type*}

private theorem expectation_filter_preimage (S : Finset α) (M : Finset β)
    (tag : α → β) (htag : Function.Injective tag)
    (hM : ∀ r ∈ S, tag r ∈ M) (p : β → ℝ) (f : Finset α → ℝ) :
    expectation M p (fun A => f (S.filter fun r => tag r ∈ A)) =
      expectation S (fun r => p (tag r)) f := by
  induction S using Finset.induction_on generalizing M f with
  | empty =>
    simp only [Finset.filter_empty]
    unfold expectation
    rw [← Finset.sum_mul, total, one_mul]
    simp [bernoulliWeight]
  | @insert r S hr ih =>
    let M' := M.erase (tag r)
    have hErase : tag r ∉ M' := Finset.notMem_erase _ _
    have hIns : insert (tag r) M' = M :=
      Finset.insert_erase (hM r (Finset.mem_insert_self r S))
    have hSmall : ∀ s ∈ S, tag s ∈ M' := by
      intro s hs
      exact Finset.mem_erase.mpr
        ⟨fun h => hr (htag h ▸ hs), hM s (Finset.mem_insert_of_mem hs)⟩
    have hAbsent (A : Finset β) (hA : A ∈ M'.powerset) :
        (insert r S).filter (fun s => tag s ∈ A) = S.filter (fun s => tag s ∈ A) := by
      have hNot : tag r ∉ A := fun h => hErase (Finset.mem_powerset.mp hA h)
      ext s
      by_cases h : s = r
      · subst s
        simp [hNot]
      · simp [h]
    have hPresent (A : Finset β) :
        (insert r S).filter (fun s => tag s ∈ insert (tag r) A) =
          insert r (S.filter (fun s => tag s ∈ A)) := by
      ext s
      by_cases h : s = r
      · subst s
        simp
      · have hne : tag s ≠ tag r := fun he => h (htag he)
        simp [h, hne]
    have ha :
        expectation M' p (fun A => f ((insert r S).filter fun s => tag s ∈ A)) =
          expectation S (fun s => p (tag s)) f := by
      calc
        _ = expectation M' p (fun A => f (S.filter fun s => tag s ∈ A)) := by
          unfold expectation
          exact Finset.sum_congr rfl fun A hA => by simp only [hAbsent A hA]
        _ = _ := ih M' hSmall f
    have hb :
        expectation M' p (fun A => f ((insert r S).filter fun s => tag s ∈ insert (tag r) A)) =
          expectation S (fun s => p (tag s)) (fun J => f (insert r J)) := by
      calc
        _ = expectation M' p (fun A => f (insert r (S.filter fun s => tag s ∈ A))) := by
          simp only [hPresent]
        _ = _ := ih M' hSmall (fun J => f (insert r J))
    rw [← hIns, expectation_insert hErase, expectation_insert hr, ha, hb]

theorem expectation_high {M : Finset β} (l : Labels M) (p : β → ℝ)
    (f : Finset ℕ → ℝ) :
    expectation M p (fun a => f (high l a)) =
      expectation l.S (fun r => p (l.tag r)) f :=
  expectation_filter_preimage l.S M l.tag l.left.injective l.mem p f

private theorem chance_eq_expectation (M : Finset α) (p : α → ℝ) (event : Finset α → Prop) :
    chance M p event = expectation M p (fun A => if event A then 1 else 0) := by
  simp [chance, expectation, Finset.sum_filter]

theorem chance_high {M : Finset β} (l : Labels M) (p : β → ℝ) (e : Finset ℕ → Prop) :
    chance M p (fun a => e (high l a)) = chance l.S (fun r => p (l.tag r)) e := by
  simpa only [chance_eq_expectation] using
    expectation_high l p (fun a => if e a then 1 else 0)

theorem chance_le_high {M : Finset β} (l : Labels M) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (good : Finset β → Prop) (e : Finset ℕ → Prop)
    (hgood : ∀ a ∈ M.powerset, good a → e (high l a)) :
    chance M p good ≤ chance l.S (fun r => p (l.tag r)) e := by
  rw [← chance_high l p e]
  unfold chance
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨hA, hG⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hA, hgood a hA hG⟩
  · intro a ha _
    exact positive hp a (Finset.mem_filter.mp ha).1

end FiveCycle.WordProject
end

/- Upstream section MixSuccess. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.TestSpectrum FiveCycle.WordRange
open FiveCycle.NeighbourSupport FiveCycle.MasterRecord
open FiveCycle.MasterAverage FiveCycle.JointBernoulli FiveCycle.MixPair FiveCycle.MixTest

namespace FiveCycle.MixSuccess

variable {ι β κ : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d} {R : ℕ → ℕ}
    {T : Finset ℕ} {m J L H : ℕ}
    {r : ∀ a, ℕ → (ZMod (R a))ˣ}

set_option maxHeartbeats 480000 in
structure Input (P : Population ι l d) (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (T : Finset ℕ) (m J : ℕ) where
  D : Finset (ℕ × ℕ)
  C : ℕ → ℕ
  t : ℕ → ℝ
  pos : ∀ j ∈ Finset.Ioc m J, 0 < t j
  lt : m < J
  max : J ≤ P.qmax
  card : ∀ j ∈ Finset.Ioc m J, ∀ b ∈ T, (bucket R J j b).card ≤ C j
  reg : ∀ j ∈ Finset.Ioc m J, regular r P T J j D

variable (U : Input P r T m J)

set_option maxHeartbeats 480000 in
noncomputable def fee (j : ℕ) : ℝ :=
  ((T.card : ℝ) * T.card) *
    (((U.C j : ℝ) * U.C j) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s)) / U.t j

set_option maxHeartbeats 480000 in
def valid (a : Finset β) : Prop :=
  ∀ j ∈ Finset.Ioc m J, ((pairs P r T J j a).card : ℝ) ≤ U.t j

set_option maxHeartbeats 480000 in
theorem success (base : Finset β → Prop) :
    chance M P.p base - (∑ j ∈ Finset.Ioc m J, fee U j) ≤
      chance M P.p (fun a => base a ∧ valid U a) := by
  let I := Finset.Ioc m J
  let bad (j : ↥I) (a : Finset β) := U.t j.val ≤ ((pairs P r T J j.val a).card : ℝ)
  rw [← Finset.sum_coe_sort I (fee U)]
  refine WordGap.remove P.prob base _ bad _ ?_ ?_
  · intro a _ _ hn
    by_contra hb
    apply hn
    intro j hj
    exact le_of_not_ge (fun h => hb ⟨⟨j,hj⟩,h⟩)
  · intro j
    have hj := Finset.mem_Ioc.mp j.property
    have hh : chance M P.p (fun a => base a ∧ bad j a) ≤ chance M P.p (bad j) := by
      unfold chance
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1,ha.2.2⟩
      · intro a ha _
        exact MasterBernoulli.positive P.prob a (Finset.mem_filter.mp ha).1
    exact hh.trans (price P r T (Nat.zero_le m |>.trans_lt hj.1) (hj.2.trans U.max)
      (U.card j.val j.property) (U.pos j.val j.property))

set_option maxHeartbeats 480000 in
noncomputable def loss (L H : ℕ) {a : Finset β} (c : Cut P a) : ℝ :=
  ∑ j ∈ Finset.Ioc m J, (size c L H J j : ℝ) * Real.sqrt (U.D.card + U.t j)

set_option maxHeartbeats 480000 in
def both (L H : ℕ) (a : Finset β) : Prop :=
  WordGap.gap P L H a ∧
  ∀ (c : Cut P a) (ε : ℝ) (z : ℕ), 0 ≤ ε → ε ≤ c.δ → (J : ℝ)^2 * ε ≤ c.δ →
    loss U L H c ≤ z → test r c T m H z ε

set_option maxHeartbeats 480000 in
theorem combine {a : Finset β} (hg : WordGap.gap P L H a) (hv : valid U a) :
    both U L H a :=
  ⟨hg,fun c _ _ he he' hs hcost =>
    of_pairs r c hg he he' hs U.lt U.reg U.t hv hcost⟩

set_option maxHeartbeats 480000 in
theorem project [Nonempty ι] [Fintype κ] {A : κ → Band P}
    (hc : WordGap.covers A L H) (base : Finset β → Prop)
    (ht : ∀ a ∈ M.powerset, base a → ∀ j, fits (A j) a)
    (event : Finset ℕ → Prop)
    (h : ∀ a ∈ M.powerset, base a → both U L H a → event (WordLabels.high l a)) :
    chance M P.p base - (∑ j, Real.sqrt (cost (A j))) - (∑ j ∈ Finset.Ioc m J, fee U j) ≤
      chance l.S (fun i => P.p (l.tag i)) event := by
  have he := WordGap.success hc base ht
  have hm := success U (fun a => base a ∧ WordGap.gap P L H a)
  refine ((sub_le_sub he le_rfl).trans hm).trans ?_
  exact WordProject.chance_le_high l P.p P.prob _ event
    (fun a ha hg => h a ha hg.1.1 (combine U hg.1.2 hg.2))

end FiveCycle.MixSuccess
end

/- Upstream section CutSample. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.TestSpectrum FiveCycle.WordRange
open FiveCycle.MasterPlacement FiveCycle.MasterDeletion FiveCycle.MixSuccess
open FiveCycle.NeighbourSupport FiveCycle.NeighbourFullNeighbours FiveCycle.NeighbourProduct

namespace FiveCycle.CutSample

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ} [NeZero d]
    {l : Labels M} {P : Population ι l d} {a : Finset β}
    {T F S X : Finset ℕ} {R : ℕ → ℕ} [∀ b, NeZero (R b)]
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J L H t k : ℕ} {e quota : ℝ}

omit [NeZero d] in
set_option maxHeartbeats 500000 in
theorem nonzero (c : Cut P a) : NeZero (modulus c.T) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (c.hT p hp).ne_zero⟩

set_option maxHeartbeats 500000 in
structure Old (U : Input P r T m J) (F X : Finset ℕ) (c : Cut P a)
    (L H k t : ℕ) (e quota : ℝ) where
  avoid : Disjoint X c.T
  small : c.T.card ≤ P.k
  sub : F ⊆ c.C.image P.b
  target : ℕ
  paidRep : ∀ i ∈ c.C.image P.b, (P.v i : ZMod d) = i
  primes : ∀ i ∈ c.C.image P.b, i.Prime ∧ 13 < i ∧ Residues i
  old : ∀ i ∈ c.C.image P.b, OldConditions i target d (modulus c.T)
  hd : 16 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : target ^ 4 ≡ 1 [MOD d]
  p : ℝ
  hp : 0 ≤ p
  hp1 : p ≤ 1
  A : ℕ
  q : ℝ
  eq : q = 1 - (1-p)^A
  hq : 0 < q
  hq1 : q < 1
  E : ℕ
  hm : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ E
  hL : E ∣ A
  paid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ A
  label : 2 ^ (Monoid.exponent (ZMod (modulus c.T))ˣ).factorization 2 ∣ A
  ε : ℝ
  hε : 0 ≤ ε
  hδ : ε ≤ c.δ
  power : (J : ℝ)^2 * ε ≤ c.δ
  N : ℕ
  n : ℕ
  z : ℕ
  hN : P.X ^ P.k ≤ 2 ^ N
  scale : (N : ℝ)^2 * ((E : ℝ)^2 * ε) ≤ c.δ
  hn : n ≤ T.card
  quota_le : quota ≤ n
  loss_le : loss U L H c ≤ z
  sieve : letI := nonzero c
          primeLists (split c.hT).symm (c.C.image P.b) T P.v c.y R r target E A L (n+z) p q ε
  he : 0 ≤ e
  scaleF : (F.card : ℝ) * c.δ ≤ e^2
  htpos : 0 < t
  hH : t ^ P.k * P.X ^ (k - 1) ≤ H

set_option maxHeartbeats 500000 in
noncomputable def emptyUnit (_ : ℕ) : (ZMod (modulus ∅))ˣ := 1

set_option maxHeartbeats 500000 in
theorem empty_rep (i : ℕ) : (emptyUnit i : ZMod (modulus ∅)) = i := by
  simp only [Finset.prod_empty]
  exact Subsingleton.elim _ _

set_option maxHeartbeats 500000 in
theorem ready_of_old (hS : Primes S) (b : ℕ → (ZMod (modulus S))ˣ)
    (hb : ∀ i ∈ F, (b i : ZMod (modulus S)) = i)
    {U : Input P r T m J} {c : Cut P a} (o : Old U F X c L H k t e quota)
    (hg : both U L H a) (hsel : WordLabels.high l a ⊆ S) :
    ready F b P.v emptyUnit r (includeAt hS) T X (WordLabels.high l a) P.k k t e quota := by
  letI : NeZero (modulus c.T) := nonzero c
  letI : ∀ i : c.T, NeZero i.val := fun i => ⟨(c.hT _ i.property).ne_zero⟩
  letI : ∀ i : c.T, IsCyclic (ZMod i.val)ˣ := fun i => by
    letI : Fact i.val.Prime := ⟨c.hT _ i.property⟩
    infer_instance
  have hc := c.subT.trans hsel
  have hP : Primes ∅ := by simp [Primes]
  have pl := place hS hP c.hT (by simp) (hc.trans Finset.subset_union_left)
    F X (WordLabels.high l a) P.k o.small (Finset.inter_subset_right.trans c.subT)
    (o.avoid.mono_right Finset.inter_subset_right) b emptyUnit c.y hb
    (fun i _ => empty_rep i) (fun i hi => CutSize.rep c i (o.sub hi))
  refine ⟨↥c.T,inferInstance,modulus c.T,inferInstance,(fun i : c.T => i.val),
    inferInstance,inferInstance,⟨{
      ρ := (split c.hT).symm
      y := c.y
      I := excluded S c.T
      place := pl
      B := c.C.image P.b
      sub := o.sub
      target := o.target
      hu := o.paidRep
      hy := CutSize.rep c
      primes := o.primes
      old := o.old
      hd := o.hd
      ht := o.ht
      ht2 := o.ht2
      p := o.p
      hp := o.hp
      hp1 := o.hp1
      L := o.A
      q := o.q
      eq := o.eq
      hq := o.hq
      hq1 := o.hq1
      E := o.E
      M := m
      hm := o.hm
      hL := o.hL
      paid := o.paid
      label := o.label
      ε := o.ε
      δ := c.δ
      hε := o.hε
      hδ := o.hδ
      N := o.N
      bound := L
      H := H
      n := o.n
      z := o.z
      hN := CutSize.char_prod c o.small o.hN
      scale := o.scale
      hn := o.hn
      quota := o.quota_le
      gap := hg.1 c
      test := fun _ => hg.2 c o.ε o.z o.hε o.hδ o.power o.loss_le
      sieve := o.sieve
      x := P.X
      he := o.he
      scaleF := o.scaleF
      hx := Nat.zero_lt_of_lt P.hX
      htpos := o.htpos
      hcard := CutSize.unit_card c
      hH := CutSize.threshold c o.htpos o.small o.hH S hc }⟩⟩

end FiveCycle.CutSample
end

/- Upstream section HitSieve. -/
section
open scoped BigOperators Classical
open FiveCycle.NeighbourClass FiveCycle.NeighbourSupport FiveCycle.OldProjection
open FiveCycle.LocalImage FiveCycle.OldPowerImage FiveCycle.MasterCrt

namespace FiveCycle.HitSieve

variable {d Q : ℕ} [NeZero d] [NeZero Q]
    {R : ℕ → ℕ} [∀ a, NeZero (R a)]
    {r : ∀ a, ℕ → (ZMod (R a))ˣ} {T B F W : Finset ℕ}
    {u : ℕ → (ZMod d)ˣ} {v : ℕ → (ZMod Q)ˣ}
    {target E A L total Y k X : ℕ} {p ε cap : ℝ}

set_option maxHeartbeats 560000 in
def Lists (W T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (R : ℕ → ℕ)
    (target E A L total : ℕ) (S : Finset ℕ) (hS : Primes S) : Prop :=
  ∀ (m : ↥S → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ L^2 →
    let K := localImage (split hS).symm m
    (powerImage K E).index ≤ L^2 * Nat.card {z : (ZMod (modulus S))ˣ // z ^ E = 1} →
    ∀ g : oldGroup (ZMod d)ˣ K E, Odd (orderOf (g ^ A)) →
      (∃ J ⊆ W, (∏ i ∈ J, u i) = g.1) →
      ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U, Eligible W target a (R a) K E (g ^ A)

set_option maxHeartbeats 560000 in
structure Bounds (d X Y k E A : ℕ) (cap p ε : ℝ) : Prop where
  hp : 0 < p
  hp1 : p ≤ 1
  hA : 0 < A
  hE : 0 < E
  he : 0 ≤ ε
  half : (A : ℝ)*p ≤ 1/2
  coll : 64 * A * cap * (p * (E : ℝ)^k)^2 ≤ 1
  hlog : ((A : ℝ) + 1) * Real.log (2 * ((d * (X * Y) : ℕ) : ℝ)) < p*ε/4

omit [NeZero d] in
set_option maxHeartbeats 560000 in
theorem union_prob (b : Bounds d X Y k E A cap p ε) :
    0 < 1 - (1-p)^A ∧ 1 - (1-p)^A < 1 := by
  obtain ⟨hl,hu⟩ := OldPrimeList.union_bounds b.hp.le b.hp1 b.hA
  exact ⟨b.hp.trans_le hl,hu.trans_lt (b.half.trans_lt (by norm_num))⟩

set_option maxHeartbeats 560000 in
theorem supply {S : Finset ℕ} (hS : Primes S) [NeZero (modulus S)]
    (v : ℕ → (ZMod (modulus S))ˣ) (b : Bounds d X Y k E A cap p ε)
    (hQ : modulus S ≤ X) (hB : B ⊆ W) (hcap : (B.card : ℝ) ≤ cap)
    (hes : ε ≤ B.card) (hs : 0 < B.card) (hY : 0 < Y)
    (hrough : ∀ a ∈ T, Squarefree (R a) ∧ (R a).primeFactors.card ≤ k ∧ R a ≤ Y)
    (hlift : ∀ a ∈ T, ∀ i ∈ W, (r a i : ZMod (R a)) = i)
    (hlists : Lists W T u R target E A L total S hS) :
    primeLists (split hS).symm B T u v R r target E A L total p (1 - (1-p)^A) ε := by
  have hd : 0 < d := NeZero.pos _
  have hq : 0 < modulus S := NeZero.pos _
  refine OldPrimeList.of_eligible (split hS).symm B T u v R r target E A L total k Y
    p _ ε b.he hes hs b.hp b.hp1 b.hA b.hE rfl b.half ?_ ?_ hrough
    (fun a ha i hi => hlift a ha i (hB hi)) ?_
  · refine le_trans ?_ b.coll
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity)) (sq_nonneg _)
  · refine lt_of_le_of_lt ?_ b.hlog
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (Nat.mul_le_mul_left d (Nat.mul_le_mul_right Y hQ))) (by norm_num))) (by positivity)
  · intro m hm hmL K hindex g hodd hrep
    obtain ⟨J,hJ,hg⟩ := hrep
    have hu : (∏ i ∈ J, u i) = g.1 := by
      rw [← hg]
      exact (map_prod (MonoidHom.fst _ _) (labels K E u v) J).symm
    obtain ⟨U,hU,hn,he⟩ := hlists m hm hmL hindex g hodd ⟨J,hJ.trans hB,hu⟩
    refine ⟨U,hU,hn,fun a ha => ?_⟩
    have hh := he a ha
    exact ⟨fun hin => hh.outside (hB hin),hh.prime,hh.paid,hh.lift,hh.split⟩

end FiveCycle.HitSieve
end

/- Upstream section SieveLift. -/
section
open scoped BigOperators Classical
open FiveCycle.NeighbourFullNeighbours

namespace FiveCycle.SieveLift

variable {a b d p : ℕ}

set_option maxHeartbeats 480000 in
def safe (d b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → ¬ b^2 ≡ 1 [MOD p^(d.factorization p+1)]

set_option maxHeartbeats 480000 in
private theorem at_two (hd : 0 < d) (h8 : 8 ∣ d) (hb : b % 8 = 5) :
    ¬ b^2 ≡ 1 [MOD 2^(d.factorization 2+1)] := by
  have hh : 3 ≤ d.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp h8
  intro he
  have h16 : b^2 ≡ 1 [MOD 16] := he.of_dvd (pow_dvd_pow 2 (show 4 ≤ d.factorization 2+1 by omega))
  have hr : b ≡ 5 [MOD 16] ∨ b ≡ 13 [MOD 16] := by
    unfold Nat.ModEq
    omega
  rcases hr with h | h
  · exact (by decide : ¬ (5:ℕ)^2 ≡ 1 [MOD 16]) ((h.symm.pow 2).trans h16)
  · exact (by decide : ¬ (13:ℕ)^2 ≡ 1 [MOD 16]) ((h.symm.pow 2).trans h16)

set_option maxHeartbeats 480000 in
private theorem next_dvd (p d : ℕ) :
    p^(d.factorization p+1) ∣ d*p := by
  rw [pow_succ]
  exact mul_dvd_mul (Nat.ordProj_dvd d p) dvd_rfl

set_option maxHeartbeats 480000 in
private theorem perturb (hd : 0 < d) (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ d)
    {m : ℕ} (hm : ¬p ∣ m) (hb : b^2 ≡ 1 [MOD p^(d.factorization p+1)]) :
    ¬ (b+d*m)^2 ≡ 1 [MOD p^(d.factorization p+1)] := by
  have hn : ¬ p ∣ b := by
    intro hh
    have hu := hb.of_dvd (dvd_pow_self p (Nat.succ_ne_zero (d.factorization p)))
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hu.symm.trans
      (dvd_pow (by exact hh) (by decide : 2 ≠ 0)).modEq_zero_nat))
  have hh : ¬ p ∣ m * (2*b+d*m) := by
    intro hu
    have he := (hp.dvd_mul.mp hu).resolve_left hm
    have hh' := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h m)).mpr he
    exact hn ((hp.dvd_mul.mp hh').resolve_left
      (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)))
  intro he
  rw [show (b+d*m)^2 = b^2 + d*(m*(2*b+d*m)) by ring] at he
  have hs : p^(d.factorization p+1) ∣ d*(m*(2*b+d*m)) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' (b^2)
    rw [add_zero]
    exact he.trans hb.symm
  have hc := (hp.coprime_iff_not_dvd.mpr hh).pow_left (d.factorization p+1)
  exact Nat.pow_succ_factorization_not_dvd hd.ne' hp (hc.dvd_of_dvd_mul_right hs)

set_option maxHeartbeats 480000 in
theorem exists_safe (hd : 0 < d) (h8 : 8 ∣ d) (hb : b % 8 = 5) :
    ∃ c : ℕ, c ≡ b [MOD d] ∧ safe d c := by
  let S := d.primeFactors.filter fun p => ¬ b^2 ≡ 1 [MOD p^(d.factorization p+1)]
  let m := ∏ p ∈ S, p
  have he : b+d*m ≡ b [MOD d] := by
    simpa only [add_zero] using (dvd_mul_right d m).modEq_zero_nat.add_left b
  refine ⟨b+d*m,he,?_⟩
  intro p hp h
  by_cases hp2 : p = 2
  · subst p
    exact at_two hd h8 ((he.of_dvd h8).trans (show b ≡ 5 [MOD 8] from hb))
  by_cases hs : b^2 ≡ 1 [MOD p^(d.factorization p+1)]
  · apply perturb hd hp hp2 h _ hs
    intro hm
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hm
    obtain ⟨hqd,hqn⟩ := Finset.mem_filter.mp hq
    have hh := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hqd).1).mp hpq
    exact hqn (hh ▸ hs)
  · have hm : p ∣ m := Finset.dvd_prod_of_mem (fun p : ℕ => p)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne'⟩,hs⟩)
    have hu := (next_dvd p d).trans (mul_dvd_mul (dvd_refl d) hm)
    have hc : b+d*m ≡ b [MOD p^(d.factorization p+1)] := by
      simpa only [add_zero] using hu.modEq_zero_nat.add_left b
    exact fun hbad => hs ((hc.symm.pow 2).trans hbad)

set_option maxHeartbeats 480000 in
theorem valuation (hs : safe d b) (ha : a ≡ b [MOD d^2]) (hp : p.Prime) (h : p ∣ d) :
    (a^2-1).factorization p ≤ d.factorization p := by
  by_cases hz : a^2-1 = 0
  · simp [hz]
  by_contra! hlt
  have he := (hp.pow_dvd_iff_le_factorization hz).mpr (Nat.succ_le_of_lt hlt)
  have hh : 1 ≡ a^2 [MOD p^(d.factorization p+1)] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ a^2)).mpr he
  have hd : p^(d.factorization p+1) ∣ d^2 := by
    rw [sq]
    exact (next_dvd p d).trans (mul_dvd_mul dvd_rfl h)
  exact hs p hp h (((ha.of_dvd hd).symm.pow 2).trans hh.symm)

end FiveCycle.SieveLift
end

/- Upstream section SievePaid. -/
section
open scoped BigOperators Classical
open FiveCycle.NeighbourFullNeighbours FiveCycle.SieveLift

namespace FiveCycle.SievePaid

set_option maxHeartbeats 480000 in
abbrev small := 16 * 3 * 5 * 7 * 11 * 13

variable {a b d t A : ℕ}

set_option maxHeartbeats 480000 in
theorem residues (ht : Residues t) (ha : a ≡ t [MOD small]) : Residues a := by
  have hh (r : ℕ) (hr : r ∣ small) : a % r = t % r := ha.of_dvd hr
  exact ⟨(hh 16 (by decide)).trans ht.1,
    (hh 3 (by decide)).trans ht.2.1,
    (hh 5 (by decide)).trans ht.2.2.1,
    (hh 7 (by decide)).trans ht.2.2.2.1,
    (hh 11 (by decide)).trans ht.2.2.2.2.1,
    (hh 13 (by decide)).trans ht.2.2.2.2.2⟩

set_option maxHeartbeats 480000 in
private theorem fixed {r : ℕ} [NeZero r] (hr : r ∣ d)
    (x : (ZMod d)ˣ) (he : Nat.totient r ∣ A)
    (ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t) :
    a ≡ t [MOD r] := by
  have hc : Nat.card (ZMod r)ˣ = Nat.totient r := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  have hx : ZMod.unitsMap hr (x^A) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard _).trans (hc ▸ he))
  have hy : ZMod.castHom hr (ZMod r) (↑(x ^ A) : ZMod d) = 1 := by
    have hu := congrArg (fun u : (ZMod r)ˣ => (u : ZMod r)) hx
    rw [ZMod.unitsMap_val] at hu
    exact hu
  have hu := congrArg (ZMod.castHom hr (ZMod r)) ha
  rw [map_mul,map_natCast,hy,mul_one,map_natCast] at hu
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hu

/- The exponent of the unit group modulo 16 is four. -/
theorem pow_four_unit (x : (ZMod 16)ˣ) : x^4 = 1 := by
  let n := (x.val : ZMod 16).val
  have hn : n < 16 := ZMod.val_lt _
  have hc : n.Coprime 16 := ZMod.val_coe_unit_coprime x
  have he : n^4 ≡ 1 [MOD 16] :=
    (show ∀ z : Fin 16, z.val.Coprime 16 → z.val^4 ≡ 1 [MOD 16] by decide) ⟨n,hn⟩ hc
  apply Units.ext
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  rw [Nat.cast_pow,Nat.cast_one,show (n : ZMod 16) = x.val from ZMod.natCast_zmod_val _] at hh
  exact hh

theorem fixed16 (hr : 16 ∣ d) (x : (ZMod d)ˣ) (hA : 60 ∣ A)
    (ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t) : a ≡ t [MOD 16] := by
  have hx : ZMod.unitsMap hr (x^A) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr (pow_four_unit _)).trans ((by decide : 4 ∣ 60).trans hA))
  have hy : ZMod.castHom hr (ZMod 16) (↑(x ^ A) : ZMod d) = 1 := by
    have hu := congrArg (fun u : (ZMod 16)ˣ => (u : ZMod 16)) hx
    rw [ZMod.unitsMap_val] at hu
    exact hu
  have hu := congrArg (ZMod.castHom hr (ZMod 16)) ha
  rw [map_mul,map_natCast,hy,mul_one,map_natCast] at hu
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hu

set_option maxHeartbeats 480000 in
theorem paid_residues (hd : small ∣ d) (ht : Residues t)
    (x : (ZMod d)ˣ) (hA : 60 ∣ A) (ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t) :
    Residues a := by
  have hh (r : ℕ) [NeZero r] (hr : r ∣ small) (he : Nat.totient r ∣ 60) :
      a % r = t % r := fixed (hr.trans hd) x (he.trans hA) ha
  exact ⟨(fixed16 ((by decide : 16 ∣ small).trans hd) x hA ha).trans (show t ≡ 5 [MOD 16] from ht.1),
    (hh 3 (by decide) (by decide)).trans ht.2.1,
    (hh 5 (by decide) (by decide)).trans ht.2.2.1,
    (hh 7 (by decide) (by decide)).trans ht.2.2.2.1,
    (hh 11 (by decide) (by decide)).trans ht.2.2.2.2.1,
    (hh 13 (by decide) (by decide)).trans ht.2.2.2.2.2⟩

set_option maxHeartbeats 480000 in
theorem lift [NeZero d] (hd : small ∣ d) (ht : Residues t) (ht2 : t ^ 4 ≡ 1 [MOD d])
    (x : (ZMod d)ˣ) (hA : 60 ∣ A) :
    ∃ b : ℕ, b.Coprime d ∧ Residues b ∧ safe d b ∧
      (b : ZMod d) * (↑(x ^ A) : ZMod d) = t := by
  have hr : (t : ZMod d)^4 = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht2
  let y : (ZMod d)ˣ := ⟨t,(t:ZMod d)^3,by rw [mul_comm,← pow_succ]; exact hr,
    by rw [← pow_succ]; exact hr⟩
  let v := y * (x ^ A)⁻¹
  let a := (v : ZMod d).val
  have hu : (a : ZMod d) = (v : ZMod d) := ZMod.natCast_zmod_val _
  have ha : (a : ZMod d) * (↑(x ^ A) : ZMod d) = t := by
    rw [hu,← Units.val_mul,show v * x^A = y by simp [v]]
  have hs := paid_residues hd ht x hA ha
  obtain ⟨b,hb,hc⟩ := exists_safe (NeZero.pos d) ((by decide : 8 ∣ small).trans hd) (show a % 8 = 5 by have := hs.1; omega)
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  refine ⟨b,?_,residues hs (hb.of_dvd hd),hc,by rw [h,ha]⟩
  exact (ZMod.isUnit_iff_coprime b d).mp (by rw [h,hu]; exact v.isUnit)

end FiveCycle.SievePaid
end

/- Upstream section HitExponent. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.HitExponent

theorem label (S : Finset ℕ) (hS : Primes S) (A : ℕ) (hA : 0 < A)
    (h : ∀ r ∈ S, 2 ^ (r - 1).factorization 2 ∣ A) :
    2 ^ (Monoid.exponent (ZMod (modulus S))ˣ).factorization 2 ∣ A := by
  let B := ∏ r ∈ S, ordCompl[2] (r - 1)
  have hLocalPos (r : ℕ) (hr : r ∈ S) : 0 < r - 1 := Nat.sub_pos_of_lt (hS r hr).one_lt
  have hOddPart (r : ℕ) (hr : r ∈ S) : 0 < ordCompl[2] (r - 1) :=
    Nat.ordCompl_pos 2 (hLocalPos r hr).ne'
  have hB : 0 < B := Finset.prod_pos hOddPart
  have hBVal : B.factorization 2 = 0 := by
    unfold B
    rw [Nat.factorization_prod_apply (fun r hr => (hOddPart r hr).ne')]
    exact Finset.sum_eq_zero fun r hr => Nat.factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_ordCompl Nat.prime_two (hLocalPos r hr).ne')
  have hLocal (r : ℕ) (hr : r ∈ S) : r - 1 ∣ A * B := by
    calc
      _ = 2 ^ (r - 1).factorization 2 * ordCompl[2] (r - 1) :=
        (Nat.ordProj_mul_ordCompl_eq_self (r - 1) 2).symm
      _ ∣ _ := mul_dvd_mul (h r hr) (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (s - 1)) hr)
  have hGlobal : Monoid.exponent (ZMod (modulus S))ˣ ∣ A * B := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    apply (split hS).injective
    rw [map_pow, map_one]
    funext r
    change (split hS x r) ^ (A * B) = 1
    letI : NeZero r.val := ⟨(hS _ r.property).ne_zero⟩
    have hc : Nat.card (ZMod r.val)ˣ = r.val - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (hS _ r.property)]
    have hd := orderOf_dvd_natCard (split hS x r)
    rw [hc] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp (hd.trans (hLocal r.val r.property))
  have hExp : Monoid.exponent (ZMod (modulus S))ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hVal := ((Nat.factorization_le_iff_dvd hExp (mul_ne_zero hA.ne' hB.ne')).mpr hGlobal) 2
  rw [Nat.factorization_mul hA.ne' hB.ne', Finsupp.add_apply, hBVal, add_zero] at hVal
  exact (pow_dvd_pow 2 hVal).trans (Nat.ordProj_dvd A 2)

end FiveCycle.HitExponent
end

/- Upstream section SieveCoset. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.OldOddPower

namespace FiveCycle.SieveCoset

variable {Q A E a p : ℕ}

set_option maxHeartbeats 480000 in
def meets (a : ℕ) (H : Subgroup (ZMod Q)ˣ) (x : (ZMod Q)ˣ) (A : ℕ) : Prop :=
  ∃ y ∈ H, (a : ZMod Q) * (↑(x ^ A * y) : ZMod Q) + 1 = 0

set_option maxHeartbeats 480000 in
def powers (H : Subgroup (ZMod Q)ˣ) (E : ℕ) :=
  ∀ y ∈ H, ∃ z : (ZMod Q)ˣ, z ^ E = y

set_option maxHeartbeats 480000 in
theorem odd_power {S : Finset ℕ} (hS : Primes S) (hE : 0 < E)
    (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {H : Subgroup (ZMod (modulus S))ˣ} (hc : powers H E)
    {x : (ZMod (modulus S))ˣ} (hA : E ∣ A) (ha : meets a H x A) :
    ∃ n : ℕ, Odd n ∧ modulus S ∣ a^n + 1 := by
  obtain ⟨y,hy,h⟩ := ha
  obtain ⟨z,rfl⟩ := hc y hy
  obtain ⟨m,rfl⟩ := hA
  rw [Nat.mul_comm E m,pow_mul,← mul_pow] at h
  obtain ⟨n,ho,hn⟩ := exists_odd_power_of_exponent (HitExponent.label S hS E hE ht)
    (x^m * z)
  have he := congrArg (fun u : ZMod (modulus S) => u ^ n) (eq_neg_of_add_eq_zero_left h)
  have hf := congrArg (Units.coeHom (ZMod (modulus S))) hn
  rw [map_pow,map_one] at hf
  change (↑((x^m*z)^E) : ZMod (modulus S))^n = 1 at hf
  rw [mul_pow,hf,mul_one,ho.neg_one_pow] at he
  refine ⟨n,ho,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,he,neg_add_cancel]

set_option maxHeartbeats 480000 in
theorem exclude (hp : 2 < p) (hq : p ∣ Q) (ha : 1 ≤ a)
    (hn : ∃ n : ℕ, Odd n ∧ Q ∣ a^n + 1) : ¬ p ∣ a-1 := by
  obtain ⟨n,_,hd⟩ := hn
  intro hh
  have he := (Nat.modEq_iff_dvd' ha).mpr hh
  have hu := ((he.pow n).add_right 1).trans (hq.trans hd).modEq_zero_nat
  rw [one_pow] at hu
  exact (not_le.mpr hp) (Nat.le_of_dvd (by decide : 0 < 1+1) (Nat.modEq_zero_iff_dvd.mp hu))

set_option maxHeartbeats 480000 in
theorem shared (hp : p.Prime) (hp2 : 2 < p) (hq : p ∣ Q) (ha : 1 ≤ a)
    (hn : ∃ n : ℕ, Odd n ∧ Q ∣ a^n + 1)
    (hs : ¬ p^2 ∣ a+1) (hd : p ∣ a^2-1) :
    p ∣ a+1 ∧ ¬ p^2 ∣ a^2-1 := by
  have he : a^2-1 = (a-1)*(a+1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_sub_cancel_left]
    ring
  rw [he] at hd ⊢
  have hh := exclude hp2 hq ha hn
  exact ⟨(hp.dvd_mul.mp hd).resolve_left hh, fun hbad =>
    hs (((hp.coprime_iff_not_dvd.mpr hh).pow_left 2).dvd_of_dvd_mul_left hbad)⟩

end FiveCycle.SieveCoset
end

/- Upstream section SieveSplit. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveSplit

def rough (n z : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => z < p), p

private theorem factorization_one {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hSquare : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn.ne' hpn
  have hhi : ¬2 ≤ n.factorization p := fun h =>
    hSquare ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h)
  omega

private theorem prime_products_coprime (M R : Finset ℕ) (e f : ℕ → ℕ)
    (hM : ∀ p ∈ M, p.Prime) (hR : ∀ p ∈ R, p.Prime) (hDis : Disjoint M R) :
    (∏ p ∈ M, p ^ e p).Coprime (∏ p ∈ R, p ^ f p) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact Nat.coprime_pow_primes (e p) (f q) (hM p hp) (hR q hq)
    (fun he => Finset.disjoint_left.mp hDis hp (he.symm ▸ hq))

private theorem prime_product_dvd (T : Finset ℕ) {n : ℕ}
    (h : T ⊆ n.primeFactors) : (∏ p ∈ T, p) ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd n)

theorem split (n d Q a z : ℕ) (hn : 0 < n) (hd : 0 < d) (hq : 0 < Q) (hc : d.Coprime Q)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ z →
      (p ∣ d ∧ n.factorization p ≤ d.factorization p) ∨ (p ∣ Q ∧ p ∣ a + 1 ∧ ¬p ^ 2 ∣ n))
    (hl : ∀ p : ℕ, p.Prime → p ∣ n → z < p → ¬p ^ 2 ∣ n) :
    ∃ m j : ℕ, n = m * j * rough n z ∧ m.Coprime j ∧ (m * j).Coprime (rough n z) ∧
      m ∣ d ∧ j ∣ Q ∧ j ∣ a + 1 := by
  let T := n.primeFactors.filter fun p => p ≤ z
  let M := T.filter fun p => p ∣ d
  let J := T.filter fun p => ¬p ∣ d
  let R := n.primeFactors.filter fun p => z < p
  let m := ∏ p ∈ M, p ^ n.factorization p
  let j := ∏ p ∈ J, p
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ∣ n ∧ p ≤ z := by
    obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp', Nat.dvd_of_mem_primeFactors hp', hcut⟩
  have hM (p : ℕ) (hp : p ∈ M) : p.Prime ∧ p ∣ d ∧ n.factorization p ≤ d.factorization p := by
    obtain ⟨hsmall, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpn, hcut⟩ := hT p hsmall
    rcases hs p hPrime hpn hcut with hp1 | hp2
    · exact ⟨hPrime, hp1.1, hp1.2⟩
    · exact (Nat.not_coprime_of_dvd_of_dvd hPrime.one_lt hpd hp2.1 hc).elim
  have hJ (p : ℕ) (hp : p ∈ J) : p.Prime ∧ p ∣ Q ∧ p ∣ a + 1 ∧ n.factorization p = 1 := by
    obtain ⟨hsmall, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpn, hcut⟩ := hT p hsmall
    obtain ⟨hpq, hpa, hSquare⟩ := (hs p hPrime hpn hcut).resolve_left (fun h => hpd h.1)
    exact ⟨hPrime, hpq, hpa, factorization_one hn hPrime hpn hSquare⟩
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ n.factorization p = 1 := by
    obtain ⟨hp', hcut⟩ := Finset.mem_filter.mp hp
    have hPrime := Nat.prime_of_mem_primeFactors hp'
    have hpn := Nat.dvd_of_mem_primeFactors hp'
    exact ⟨hPrime, factorization_one hn hPrime hpn (hl p hPrime hpn hcut)⟩
  have hJPower : (∏ p ∈ J, p ^ n.factorization p) = j :=
    Finset.prod_congr rfl fun p hp => by rw [(hJ p hp).2.2.2, pow_one]
  have hRPower : (∏ p ∈ R, p ^ n.factorization p) = rough n z :=
    Finset.prod_congr rfl fun p hp => by rw [(hR p hp).2, pow_one]
  have hTProd : (∏ p ∈ T, p ^ n.factorization p) = m * j := by
    rw [← hJPower]
    exact (Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ d)
      (fun p => p ^ n.factorization p)).symm
  have hProd : n = m * j * rough n z := by
    calc
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn.ne'
      _ = (∏ p ∈ T, p ^ n.factorization p) * ∏ p ∈ R, p ^ n.factorization p := by
        simpa only [T, R, not_le] using
          (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ z)
            (fun p => p ^ n.factorization p)).symm
      _ = _ := by rw [hTProd, hRPower]
  have hmd : m ∣ d := by
    have hMd : M ⊆ d.primeFactors := fun p hp =>
      (hM p hp).1.mem_primeFactors (hM p hp).2.1 hd.ne'
    calc
      _ ∣ ∏ p ∈ M, p ^ d.factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hM p hp).2.2
      _ ∣ ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hMd
      _ = _ := (Nat.prod_primeFactors_pow_factorization hd.ne').symm
  have hjQ : j ∣ Q := prime_product_dvd J fun p hp =>
    (hJ p hp).1.mem_primeFactors (hJ p hp).2.1 hq.ne'
  have hja : j ∣ a + 1 := prime_product_dvd J fun p hp =>
    (hJ p hp).1.mem_primeFactors (hJ p hp).2.2.1 (Nat.succ_ne_zero a)
  have hTR : Disjoint T R := Finset.disjoint_left.mpr fun p hp hpr =>
    (not_lt_of_ge ((hT p hp).2.2)) (Finset.mem_filter.mp hpr).2
  have hmR : m.Coprime (rough n z) := by
    simpa only [m, R, rough, pow_one] using prime_products_coprime M R n.factorization (fun _ => 1)
      (fun p hp => (hM p hp).1) (fun p hp => (hR p hp).1)
      (hTR.mono_left (Finset.filter_subset _ _))
  have hjR : j.Coprime (rough n z) := by
    simpa only [j, R, rough, pow_one] using prime_products_coprime J R (fun _ => 1) (fun _ => 1)
      (fun p hp => (hJ p hp).1) (fun p hp => (hR p hp).1)
      (hTR.mono_left (Finset.filter_subset _ _))
  exact ⟨m, j, hProd, hc.of_dvd hmd hjQ, Nat.coprime_mul_iff_left.mpr ⟨hmR, hjR⟩, hmd, hjQ, hja⟩

end FiveCycle.SieveSplit
end

/- Upstream section SieveClass. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveCoset FiveCycle.SievePaid FiveCycle.SieveLift
open FiveCycle.NeighbourClass FiveCycle.NeighbourFullNeighbours FiveCycle.OldProjection
open FiveCycle.OldPowerImage

namespace FiveCycle.SieveClass

variable {S : Finset ℕ} {a b d Q A E z t : ℕ} {W : Finset ℕ}

set_option maxHeartbeats 550000 in
structure Allowed (a b d z A : ℕ) (H : Subgroup (ZMod Q)ˣ) (x : (ZMod Q)ˣ) : Prop where
  prime : a.Prime
  paid : a ≡ b [MOD d^2]
  high : meets a H x A
  lift : ∀ p : ℕ, p.Prime → p ∣ Q → ¬ p^2 ∣ a+1
  sieve : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d → p ∣ a^2-1 → p ∣ Q

set_option maxHeartbeats 550000 in
theorem project {K : Subgroup (ZMod Q)ˣ} {x : (ZMod Q)ˣ}
    (h : meets a (powerImage K E) x A) :
    ∃ w : (ZMod Q)ˣ, (a : ZMod Q) * (w : ZMod Q) + 1 = 0 ∧
      QuotientGroup.mk' (powerImage K E) w = (QuotientGroup.mk' (powerImage K E) x)^A := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨x^A*y,he,?_⟩
  have hh : QuotientGroup.mk' (powerImage K E) y = 1 :=
    (QuotientGroup.eq_one_iff y).mpr hy
  rw [map_mul,map_pow,hh,mul_one]

set_option maxHeartbeats 550000 in
theorem factors (hS : Primes S) (hd : 0 < d) (hc : d.Coprime (modulus S))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ modulus S → 2 < p)
    (hE : 0 < E) (hdiv : E ∣ A) (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {H : Subgroup (ZMod (modulus S))ˣ} {x : (ZMod (modulus S))ˣ} (hh : powers H E)
    (hb : safe d b) (ha : Allowed a b d z A H x)
    (hl : ∀ p : ℕ, p.Prime → z < p → ¬ p^2 ∣ a^2-1) :
    ∃ m j : ℕ, a^2-1 = m * j * SieveSplit.rough (a^2-1) z ∧ m.Coprime j ∧
      (m*j).Coprime (SieveSplit.rough (a^2-1) z) ∧ m ∣ d ∧ j ∣ modulus S ∧ j ∣ a+1 := by
  have hn := odd_power hS hE ht hh hdiv ha.high
  have hq : 0 < modulus S := Finset.prod_pos fun p hp => (hS p hp).pos
  have hpos : 0 < a^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha.prime.one_lt (by decide : 2 ≠ 0))
  refine SieveSplit.split _ _ _ _ _ hpos hd hq hc ?_ (fun p hp _ hz => hl p hp hz)
  intro p hp hpn hsmall
  by_cases h : p ∣ d
  · exact Or.inl ⟨h,valuation hb ha.paid hp h⟩
  · have hq' := ha.sieve p hp hsmall h hpn
    exact Or.inr ⟨hq',shared hp (hodd p hp hq') hq' ha.prime.one_le hn (ha.lift p hp hq') hpn⟩

set_option maxHeartbeats 550000 in
theorem eligible (hS : Primes S) (hd : 0 < d) (hd' : small ∣ d) (hc : d.Coprime (modulus S))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ modulus S → 2 < p)
    (hE : 0 < E) (hdiv : E ∣ A) (ht : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    {K : Subgroup (ZMod (modulus S))ˣ} (g : oldGroup (ZMod d)ˣ K E)
    {x : (ZMod (modulus S))ˣ} (hx : QuotientGroup.mk' (powerImage K E) x = g.2)
    (hb : safe d b) (hres : Residues b)
    (he : (b : ZMod d) * (↑(g.1 ^ A) : ZMod d) = t)
    (ha : Allowed a b d z A (powerImage K E) x) (hout : a ∉ W) (h13 : 13 < a)
    (hl : ∀ p : ℕ, p.Prime → z < p → ¬ p^2 ∣ a^2-1) :
    Eligible W t a (SieveSplit.rough (a^2-1) z) K E (g^A) := by
  have hh : powers (powerImage K E) E := by
    intro y hy
    obtain ⟨w,_,hw⟩ := (mem_powerImage_iff K E y).mp hy
    exact ⟨w,hw⟩
  have h : a ≡ b [MOD d] := ha.paid.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  refine ⟨hout,⟨ha.prime,h13,residues hres (h.of_dvd hd')⟩,?_,?_,
    factors hS hd hc hodd hE hdiv ht hh hb ha hl⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
    exact he
  · obtain ⟨w,hw,hy⟩ := project ha.high
    rw [hx] at hy
    exact ⟨w,hw,hy⟩

end FiveCycle.SieveClass
end

/- Upstream section SieveSquares. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveSquares

noncomputable def bad (T : Finset ℕ) (z : ℕ) : Finset ℕ :=
  T.filter fun a => ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ a ^ 2 - 1

private theorem dvd_neighbor {a p : ℕ} (ha : 1 < a) (hp : p.Prime) (hp₂ : 2 < p)
    (h : p ^ 2 ∣ a ^ 2 - 1) : p ^ 2 ∣ a - 1 ∨ p ^ 2 ∣ a + 1 := by
  have he : a - 1 + 1 = a := by omega
  have hFact : a ^ 2 - 1 = (a - 1) * (a + 1) := by
    calc
      _ = ((a - 1) + 1) ^ 2 - 1 := by rw [he]
      _ = (a - 1) * ((a - 1) + 1 + 1) := by
        have hPoly : ((a - 1) + 1) ^ 2 = (a - 1) * ((a - 1) + 1 + 1) + 1 := by ring
        rw [hPoly, Nat.add_sub_cancel]
      _ = _ := by rw [he]
  rw [hFact] at h
  by_cases hLeft : p ∣ a - 1
  · have hRight : ¬p ∣ a + 1 := by
      intro hd
      have hTwo := Nat.dvd_sub hd hLeft
      rw [show a + 1 - (a - 1) = 2 by omega] at hTwo
      exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) hTwo)
    exact Or.inl ((hp.coprime_pow_of_not_dvd hRight).symm.dvd_of_dvd_mul_right h)
  · exact Or.inr ((hp.coprime_pow_of_not_dvd hLeft).symm.dvd_of_dvd_mul_left h)

private theorem card_multiples (T : Finset ℕ) (f : ℕ → ℕ) (N d : ℕ) (hd : 0 < d)
    (hInj : Set.InjOn f (↑T : Set ℕ)) (h : ∀ a ∈ T, 0 < f a ∧ f a ≤ N) :
    (T.filter fun a => d ∣ f a).card ≤ N / d := by
  have hCount : (T.filter fun a => d ∣ f a).card ≤ (Finset.range (N / d)).card := by
    apply Finset.card_le_card_of_injOn (fun a => f a / d - 1)
    · intro a ha
      obtain ⟨haT, haDvd⟩ := Finset.mem_filter.mp ha
      have hPos : 0 < f a / d := Nat.div_pos (Nat.le_of_dvd (h a haT).1 haDvd) hd
      have hLe : f a / d ≤ N / d := Nat.div_le_div_right (h a haT).2
      exact Finset.mem_range.mpr (by change f a / d - 1 < N / d; omega)
    · intro a ha b hb heq
      obtain ⟨haT, haDvd⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbT, hbDvd⟩ := Finset.mem_filter.mp hb
      have haPos : 0 < f a / d := Nat.div_pos (Nat.le_of_dvd (h a haT).1 haDvd) hd
      have hbPos : 0 < f b / d := Nat.div_pos (Nat.le_of_dvd (h b hbT).1 hbDvd) hd
      have hDiv : f a / d = f b / d := by
        change f a / d - 1 = f b / d - 1 at heq
        omega
      apply hInj haT hbT
      have hMul := congrArg (fun t => t * d) hDiv
      simpa only [Nat.div_mul_cancel haDvd, Nat.div_mul_cancel hbDvd] using hMul
  simpa only [Finset.card_range] using hCount

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hxp : 0 < x + 1 := by positivity
  have he : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (mul_pos hx hxp)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) hxp.le

private theorem reciprocal_tail (z k : ℕ) (hz : 0 < z) :
    (∑ i ∈ Finset.range k, (1 : ℝ) / ((z : ℝ) + i + 1) ^ 2) ≤
      1 / (z : ℝ) - 1 / ((z : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have hPos : 0 < (z : ℝ) + k := by
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hz) (Nat.cast_nonneg _)
    linarith only [ih, reciprocal_step hPos]

theorem bound (T : Finset ℕ) (z Y : ℕ) (hz : 2 ≤ z)
    (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) :
    ((bad T z).card : ℝ) ≤ 2 * ((Y : ℝ) + 1) / z := by
  let k := Y + 1 - z
  let q (i : ℕ) := z + i + 1
  let band (i : ℕ) :=
    (T.filter fun a => q i ^ 2 ∣ a - 1) ∪ (T.filter fun a => q i ^ 2 ∣ a + 1)
  have hCover : bad T z ⊆ (Finset.range k).biUnion band := by
    intro a ha
    obtain ⟨haT, p, hPrime, hpz, hpDvd⟩ := Finset.mem_filter.mp ha
    obtain ⟨haOne, haY⟩ := hT a haT
    have hSide := dvd_neighbor haOne hPrime (lt_of_le_of_lt hz hpz) hpDvd
    have hP : p ≤ Y + 1 := by
      apply (le_self_pow₀ hPrime.one_lt.le (by decide : (2 : ℕ) ≠ 0)).trans
      rcases hSide with hMinus | hPlus
      · exact (Nat.le_of_dvd (by omega : 0 < a - 1) hMinus).trans (by omega)
      · exact (Nat.le_of_dvd (Nat.succ_pos a) hPlus).trans (by omega)
    let i := p - z - 1
    have hi : i ∈ Finset.range k := Finset.mem_range.mpr (by unfold i k; omega)
    have hq : q i = p := by unfold q i; omega
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union.mpr ?_⟩
    rw [hq]
    exact hSide.imp (fun h => Finset.mem_filter.mpr ⟨haT, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨haT, h⟩)
  have hBand (i : ℕ) : (band i).card ≤ 2 * ((Y + 1) / q i ^ 2) := by
    have hq : 0 < q i ^ 2 := pow_pos (by unfold q; omega) _
    have hMinus := card_multiples T (fun a => a - 1) (Y + 1) (q i ^ 2) hq
      (by
        intro a ha b hb he
        have ha' := (hT a ha).1
        have hb' := (hT b hb).1
        change a - 1 = b - 1 at he
        omega)
      (fun a ha => by obtain ⟨h1, hY⟩ := hT a ha; omega)
    have hPlus := card_multiples T (fun a => a + 1) (Y + 1) (q i ^ 2) hq
      (fun _ _ _ _ he => Nat.add_right_cancel he)
      (fun a ha => ⟨Nat.succ_pos _, Nat.add_le_add_right (hT a ha).2 1⟩)
    simpa only [two_mul] using (Finset.card_union_le _ _).trans (Nat.add_le_add hMinus hPlus)
  have hCard : (bad T z).card ≤ ∑ i ∈ Finset.range k, 2 * ((Y + 1) / q i ^ 2) :=
    ((Finset.card_le_card hCover).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun i _ => hBand i)
  have hz' : 0 < z := by omega
  calc
    _ ≤ ∑ i ∈ Finset.range k, (2 : ℝ) * (((Y + 1) / q i ^ 2 : ℕ) : ℝ) := by exact_mod_cast hCard
    _ ≤ ∑ i ∈ Finset.range k, (2 * ((Y : ℝ) + 1)) * (1 / ((z : ℝ) + i + 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hq : (0 : ℝ) < (q i : ℝ) ^ 2 := by
        have hp : (0 : ℝ) < q i := by exact_mod_cast (show 0 < q i by unfold q; omega)
        positivity
      have hd : (((Y + 1) / q i ^ 2 : ℕ) : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) / (q i : ℝ) ^ 2 :=
        (le_div_iff₀ hq).mpr (by exact_mod_cast Nat.div_mul_le_self (Y + 1) (q i ^ 2))
      have hh := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [q, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_assoc, one_mul] using hh
    _ = (2 * ((Y : ℝ) + 1)) * ∑ i ∈ Finset.range k, 1 / ((z : ℝ) + i + 1) ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← one_div]
      have hTail := (reciprocal_tail z k hz').trans
        (sub_le_self _ (by positivity : 0 ≤ (1 : ℝ) / ((z : ℝ) + k)))
      exact mul_le_mul_of_nonneg_left hTail (by positivity)

end FiveCycle.SieveSquares
end
