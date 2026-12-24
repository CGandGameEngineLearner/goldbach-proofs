import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part008
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.SieveLists in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCoset BPSW.SievePaid BPSW.SieveLift BPSW.SieveClass
open BPSW.NegFifteenClass BPSW.NegFifteenFullNeighbours BPSW.OldProjection
open BPSW.OldPowerImage BPSW.HitSieve

namespace BPSW.SieveLists

variable {S W T : Finset ℕ} {a b d Q A E z t Y L total : ℕ} {R : ℕ → ℕ}

set_option maxHeartbeats 550000 in
noncomputable def tags (T : Finset ℕ) (b d z A : ℕ) (H : Subgroup (ZMod Q)ˣ)
    (x : (ZMod Q)ˣ) := T.filter fun a => Allowed a b d z A H x

set_option maxHeartbeats 550000 in
def Lower (T : Finset ℕ) (d Q z E A L total Y : ℕ) : Prop :=
  ∀ b : ℕ, b.Coprime d → Residues b → safe d b →
  ∀ H : Subgroup (ZMod Q)ˣ, powers H E →
    H.index ≤ L^2 * Nat.card {y : (ZMod Q)ˣ // y^E = 1} →
    ∀ x : (ZMod Q)ˣ, (total : ℝ) + 2 * ((Y : ℝ) + 1) / z ≤ (tags T b d z A H x).card

set_option maxHeartbeats 550000 in
theorem lists [NeZero d] (hS : Primes S) (hd : small ∣ d) (hc : d.Coprime (modulus S))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ modulus S → 2 < p)
    (ht : Residues t) (ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → t^2 ≡ 1 [MOD M])
    (hE : 0 < E) (hdiv : E ∣ A) (hA : 60 ∣ A)
    (hp : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    (hT : ∀ a ∈ T, 13 < a ∧ a ≤ Y ∧ a ∉ W)
    (hz : 2 ≤ z) (hR : ∀ a ∈ T, R a = SieveSplit.rough (a^2-1) z)
    (h : Lower T d (modulus S) z E A L total Y) (u : ℕ → (ZMod d)ˣ) :
    Lists W T u R t E A L total S hS := by
  intro m _ _ K hindex g _ _
  obtain ⟨b,hb,hres,hs,he⟩ := SievePaid.lift hd ht ht2 g.1 hA
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (powerImage K E) g.2
  have hh : powers (powerImage K E) E := by
    intro y hy
    obtain ⟨w,_,hw⟩ := (mem_powerImage_iff K E y).mp hy
    exact ⟨w,hw⟩
  let V := tags T b d z A (powerImage K E) x
  let B := SieveSquares.bad T z
  have hv : V ⊆ T := Finset.filter_subset _ _
  have hn := h b hb hres hs (powerImage K E) hh hindex x
  have hB := SieveSquares.bound T z Y hz (fun a ha =>
    ⟨lt_trans (by decide : 1 < 13) (hT a ha).1,(hT a ha).2.1⟩)
  have hn' : total + B.card ≤ V.card := by
    exact_mod_cast (add_le_add (le_refl (total : ℝ)) hB).trans hn
  refine ⟨V \ B,Finset.sdiff_subset.trans hv,?_,?_⟩
  · have hs' := Finset.le_card_sdiff B V
    omega
  · intro a ha
    obtain ⟨hv',hb'⟩ := Finset.mem_sdiff.mp ha
    have haT := hv hv'
    obtain ⟨h13,_,hout⟩ := hT a haT
    rw [hR a haT]
    refine eligible hS (NeZero.pos d) hd hc hodd hE hdiv hp g hx hs hres he
      (Finset.mem_filter.mp hv').2 hout h13 ?_
    intro p hpr hlarge hdvd
    exact hb' (Finset.mem_filter.mpr ⟨haT,p,hpr,hlarge,hdvd⟩)

end BPSW.SieveLists
end

/- Adapted from BPSW.MixPrimitive in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.PrimitiveCrt BPSW.PrimitivePower BPSW.WordPad
open BPSW.LocalPrescription

namespace BPSW.MixPrimitive

theorem exists_character_ratio_pow {T U : Finset ℕ} (hT : Primes T) (hU : Primes U)
    (hdis : Disjoint T U) (χ : NegFifteenClass.Char (modulus T))
    (μ : NegFifteenClass.Char (modulus U)) {k : ℕ} (hk : 0 < k) (horder : k < orderOf χ) :
    ∃ S : Finset ℕ, S ⊆ T ∪ U ∧ S.Nonempty ∧
      ∃ η : DirichletCharacter ℂ (modulus S), η.IsPrimitive ∧
        ∀ (n : ℕ) (x : (ZMod (modulus T))ˣ) (y : (ZMod (modulus U))ˣ),
          (x : ZMod (modulus T)) = n → (y : ZMod (modulus U)) = n →
          η (n : ZMod (modulus S)) = (χ (Additive.ofMul x) / μ (Additive.ofMul y)) ^ k := by
  let I := T ∪ U
  let z : Word := pad hT χ / pad hU μ
  let S := active I z k
  have hI : Primes I := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hT p) (hU p)
  have hS : S ⊆ I := Finset.filter_subset _ _
  have hNonempty : S.Nonempty := by
    by_contra hEmpty
    have hPoint (p : T) : (z p.val) ^ k = 1 := by
      by_contra hActive
      exact hEmpty ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_union_left U p.property, hActive⟩⟩
    have hPow : χ ^ k = 1 := by
      apply LocalVector.injective (split hT).symm
      funext p
      have hpU : p.val ∉ U := fun hp => Finset.disjoint_left.mp hdis p.property hp
      have hz : z p.val = localChar (split hT).symm p χ := by
        change pad hT χ p.val / pad hU μ p.val = _
        rw [pad_off hU μ hpU]
        exact (div_one (pad hT χ p.val)).trans (pad_on hT χ p.property)
      change localChar (split hT).symm p (χ ^ k) = localChar (split hT).symm p 1
      rw [map_pow, map_one, ← hz]
      exact hPoint p
    exact (pow_ne_one_of_lt_orderOf hk.ne' horder) hPow
  obtain ⟨η, hPrimitive, hEta⟩ := PrimitivePower.exists_character hI z k
  refine ⟨S, hS, hNonempty, η, hPrimitive, ?_⟩
  intro n x y hx hy
  let u (p : ℕ) : (ZMod p)ˣ :=
    if hp : p ∈ T then split hT x ⟨p, hp⟩
    else if hp : p ∈ U then split hU y ⟨p, hp⟩
    else 1
  have huT (p : ℕ) (hp : p ∈ T) : (u p : ZMod p) = n := by
    simpa only [u, dif_pos hp] using split_nat hT x n hx ⟨p, hp⟩
  have huU (p : ℕ) (hp : p ∈ U) : (u p : ZMod p) = n := by
    have hn : p ∉ T := fun h => Finset.disjoint_left.mp hdis h hp
    simpa only [u, dif_neg hn, dif_pos hp] using split_nat hU y n hy ⟨p, hp⟩
  have huI (p : ℕ) (hp : p ∈ I) : (u p : ZMod p) = n :=
    (Finset.mem_union.mp hp).elim (huT p) (huU p)
  rw [hEta n u huI]
  congr 1
  change (∏ p ∈ I, (pad hT χ p / pad hU μ p) (Additive.ofMul (u p))) = _
  simp_rw [AddChar.div_apply']
  rw [Finset.prod_div_distrib,
    prod_eval hT χ I Finset.subset_union_left x u n hx huT,
    prod_eval hU μ I Finset.subset_union_right y u n hy huU]

end BPSW.MixPrimitive
end

/- Adapted from BPSW.MixSpectrum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MasterRecord BPSW.MixPair BPSW.MixTest

namespace BPSW.MixSpectrum

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)
    {T : Finset ℕ} (W : ℕ → Finset ℕ)

def large (J n : ℕ) : Prop :=
  ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
    (Fintype.card ι : ℝ) / (J : ℝ)^2 ≤ ‖∑ i, χ (P.b i : ZMod n)‖

noncomputable def exceptional (T : Finset ℕ) (J : ℕ) (v : Window P.X) :=
  (((T ×ˢ T).biUnion fun ab : ℕ × ℕ => (W ab.1 ∪ W ab.2).powerset).image modulus).filter
    fun n : ℕ => v.F ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * v.F ∧ large P J n

theorem card [Nonempty ι] {J : ℕ} (hJ : 0 < J) (hmax : 1000 * log J ≤ log P.X)
    (T : Finset ℕ) (v : Window P.X) :
    ((exceptional P W T J v).card : ℝ) ≤ v.F ^ (21 / 100 : ℝ) := by
  refine ConductorScale.card_le P.b P.inj P.prime P.hx _ ?_ (fun _ => 1)
    (fun _ => norm_one) v.pos (Nat.cast_pos.mpr hJ) v.one v.lower P.pop v.max
    hmax v.lo v.hi ?_
  · intro n hn
    obtain ⟨_,h1,h2,_⟩ := Finset.mem_filter.mp hn
    exact ⟨Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (v.one.trans h1)),h2⟩
  · intro n hn
    obtain ⟨χ,hχ,hbig⟩ := (Finset.mem_filter.mp hn).2.2.2
    exact ⟨χ,hχ,by simpa only [one_mul] using hbig⟩

noncomputable def contain (T : Finset ℕ) (n : ℕ) :=
  (T ×ˢ T).filter fun ab : ℕ × ℕ => n.primeFactors ⊆ W ab.1 ∪ W ab.2

noncomputable def common (T : Finset ℕ) :=
  (T ×ˢ T).filter fun ab : ℕ × ℕ => ¬ Disjoint (W ab.1) (W ab.2)

variable {κ : Type*} [Fintype κ]

noncomputable def bad (T : Finset ℕ) (J : ℕ) (v : κ → Window P.X) :=
  common W T ∪ Finset.univ.biUnion (fun k =>
    (exceptional P W T J (v k)).biUnion (contain W T))

theorem regular_of_windows (r : ∀ a, ℕ → (ZMod (modulus (W a)))ˣ)
    (hw : ∀ b ∈ T, Primes (W b))
    (hr : ∀ b ∈ T, ∀ i, (r b (P.b i) : ZMod (modulus (W b))) = P.b i)
    {J : ℕ} (v : κ → Window P.X)
    (cover : ∀ b ∈ T, ∀ b' ∈ T, ∀ S ⊆ W b ∪ W b', S.Nonempty →
      ∃ k, (v k).F ≤ (modulus S : ℝ) ∧ (modulus S : ℝ) ≤ 2 * (v k).F)
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ J) :
    regular r P T J j (bad P W T J v) := by
  intro b hb b' hb' hbad χ hχ μ _ k hk hkj
  have hp : (b,b') ∈ T ×ˢ T := Finset.mem_product.mpr ⟨hb,hb'⟩
  have hd : Disjoint (W b) (W b') := by
    by_contra hn
    exact hbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hn⟩))
  have ho : k < orderOf χ :=
    hkj.trans_le ((Finset.mem_filter.mp hχ).2.symm.trans_le (min_le_left (orderOf χ) J))
  obtain ⟨S,hS,hne,η,hη,he⟩ :=
    MixPrimitive.exists_character_ratio_pow (hw b hb) (hw b' hb') hd χ μ hk ho
  obtain ⟨i,hlo,hhi⟩ := cover b hb b' hb' S hS hne
  by_contra! hlarge
  have hl : large P J (modulus S) := by
    refine ⟨η,hη,?_⟩
    have hv (t) : η (P.b t : ZMod (modulus S)) = ratio r χ μ (P.b t)^k :=
      he _ _ _ (hr b hb t) (hr b' hb' t)
    simp_rw [hv]
    refine le_trans ?_ hlarge.le
    gcongr
  have hex : modulus S ∈ exceptional P W T J (v i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S,Finset.mem_biUnion.mpr
      ⟨(b,b'),hp,Finset.mem_powerset.mpr hS⟩,rfl⟩,hlo,hhi,hl⟩
  have heq : (modulus S).primeFactors = S := Nat.primeFactors_prod fun p h =>
    (Finset.mem_union.mp (hS h)).elim (hw b hb p) (hw b' hb' p)
  apply hbad
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨_,hex,Finset.mem_filter.mpr ⟨hp,?_⟩⟩⟩)
  rwa [heq]

end BPSW.MixSpectrum
end

/- Adapted from BPSW.MixBucket in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MasterRecord BPSW.MixPair BPSW.MixTest BPSW.MixSpectrum

namespace BPSW.MixBucket

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d}
    {W : ℕ → Finset ℕ} {Y B J j : ℕ}

def cap (Y B J j : ℕ) : ℕ := if j < J then j ^ B else Y ^ 2

theorem count {b : ℕ} (hw : Primes (W b)) (hn : (W b).card ≤ B)
    (hy : modulus (W b) ≤ Y ^ 2) (hj : 0 < j) :
    (bucket (fun t => modulus (W t)) J j b).card ≤ cap Y B J j := by
  let S := W b
  let V := bucket (fun t => modulus (W t)) J j b
  unfold cap
  split
  · next h =>
      have he (χ : ↥V) : χ.val ^ j = 1 := by
        have hmin : min (orderOf χ.val) J = j := (Finset.mem_filter.mp χ.property).2
        have ho : orderOf χ.val = j := by omega
        exact orderOf_dvd_iff_pow_eq_one.mp ho.dvd
      let g (χ : ↥V) : {ν : Ch (modulus S) // ν ^ j = 1} := ⟨χ.val,he χ⟩
      have hin : Function.Injective g := fun _ _ ht => Subtype.ext (congrArg (fun x : {ν : Ch (modulus S) // ν ^ j = 1} => x.val) ht)
      have hh := (Nat.card_le_card_of_injective g hin).trans (MixCount.card_power_kernel hw j)
      rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hh
      refine hh.trans ?_
      calc
        _ ≤ ∏ _p ∈ W b, j := Finset.prod_le_prod' fun p _ => Nat.gcd_le_right (p-1) hj
        _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hj hn
  · letI : NeZero (modulus (W b)) := ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (hw p hp).ne_zero⟩
    exact (Finset.card_le_univ V).trans ((MasterDraw.char_bound _).trans hy)

theorem cover {T : Finset ℕ} (hw : ∀ b ∈ T, Primes (W b))
    (hy : ∀ b ∈ T, modulus (W b) ≤ Y ^ 2)
    {F : ℝ} (hf : ∀ b ∈ T, ∀ p ∈ W b, F ≤ p)
    {κ : Type*} (v : κ → Window P.X)
    (hc : ∀ n : ℝ, F ≤ n → n ≤ (Y : ℝ) ^ 4 →
      ∃ k, (v k).F ≤ n ∧ n ≤ 2 * (v k).F)
    (b : ℕ) (hb : b ∈ T) (b' : ℕ) (hb' : b' ∈ T) (S : Finset ℕ)
    (hs : S ⊆ W b ∪ W b') (hne : S.Nonempty) :
    ∃ k, (v k).F ≤ (modulus S : ℝ) ∧ (modulus S : ℝ) ≤ 2 * (v k).F := by
  have hp : Primes (W b ∪ W b') := fun p h =>
    (Finset.mem_union.mp h).elim (hw b hb p) (hw b' hb' p)
  apply hc
  · obtain ⟨p,hp'⟩ := hne
    have hh := (Finset.mem_union.mp (hs hp')).elim (hf b hb p) (hf b' hb' p)
    exact hh.trans (Nat.cast_le.mpr (Nat.le_of_dvd
      (Finset.prod_pos fun q hq => (hp q (hs hq)).pos) (Finset.dvd_prod_of_mem id hp')))
  · have h1 : modulus S ≤ modulus (W b ∪ W b') :=
      Nat.le_of_dvd (Finset.prod_pos fun q hq => (hp q hq).pos)
        (Finset.prod_dvd_prod_of_subset _ _ id hs)
    have h2 : modulus (W b ∪ W b') ∣ modulus (W b) * modulus (W b') :=
      Dvd.intro (modulus (W b ∩ W b')) (by unfold modulus; exact Finset.prod_union_inter)
    have h3 := Nat.le_of_dvd (mul_pos
      (show 0 < modulus (W b) from Finset.prod_pos fun p h => (hw b hb p h).pos)
      (show 0 < modulus (W b') from Finset.prod_pos fun p h => (hw b' hb' p h).pos)) h2
    have h4 := (h1.trans h3).trans (Nat.mul_le_mul (hy b hb) (hy b' hb'))
    rw [← pow_add] at h4
    exact_mod_cast h4

end BPSW.MixBucket
end

/- Adapted from BPSW.MixResidue in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.MixResidue

private theorem modEq_modulus (S : Finset ℕ) (hS : Primes S) {a b : ℕ}
    (h : ∀ p ∈ S, a ≡ b [MOD p]) : a ≡ b [MOD modulus S] := by
  induction S using Finset.induction_on with
  | empty => simpa only [modulus, Finset.prod_empty] using (Nat.modEq_one (a := a) (b := b))
  | @insert p S hp ih =>
    have hPrime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hPrimes : Primes S := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hCoprime : p.Coprime (modulus S) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hPrime (hPrimes q hq)).mpr (fun he => hp (he.symm ▸ hq))
    have hProd : modulus (insert p S) = p * modulus S := Finset.prod_insert hp
    rw [hProd]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hCoprime).mp
      ⟨h p (Finset.mem_insert_self p S), ih hPrimes (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

theorem card_le (T : Finset ℕ) (Y : ℕ) (hY : ∀ b ∈ T, b ≤ Y) (S : Finset ℕ)
    (hS : Primes S)
    (hsign : ∀ b ∈ T, ∀ p ∈ S, (b : ZMod p) = 1 ∨ (b : ZMod p) = -1) :
    T.card ≤ 2 ^ S.card * (Y / modulus S + 1) := by
  let sign (b : ℕ) (p : S) : Bool := if (b : ZMod p.val) = 1 then true else false
  let f (b : ℕ) : (S → Bool) × ℕ := (sign b, b / modulus S)
  have hResidue (b : ℕ) (hb : b ∈ T) (p : S) :
      (b : ZMod p.val) = if sign b p then 1 else -1 := by
    by_cases h : (b : ZMod p.val) = 1
    · simp [sign, h]
    · simpa [sign, h] using (hsign b hb p.val p.property).resolve_left h
  have hf : Set.InjOn f (↑T : Set ℕ) := by
    intro a ha b hb heq
    have hSign : sign a = sign b := congrArg Prod.fst heq
    have hQuot : a / modulus S = b / modulus S := congrArg Prod.snd heq
    have hMod : a ≡ b [MOD modulus S] := by
      apply modEq_modulus S hS
      intro p hp
      apply (ZMod.natCast_eq_natCast_iff a b p).mp
      rw [hResidue a ha ⟨p, hp⟩, hResidue b hb ⟨p, hp⟩, hSign]
    calc
      a = a % modulus S + modulus S * (a / modulus S) := (Nat.mod_add_div a _).symm
      _ = b % modulus S + modulus S * (b / modulus S) := by
        rw [show a % modulus S = b % modulus S from hMod, hQuot]
      _ = b := Nat.mod_add_div b _
  have hBound : Set.MapsTo f (↑T : Set ℕ)
      (↑((Finset.univ : Finset (S → Bool)).product (Finset.range (Y / modulus S + 1))) :
        Set ((S → Bool) × ℕ)) := by
    intro b hb
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (hY b hb)))⟩
  calc
    _ ≤ ((Finset.univ : Finset (S → Bool)).product (Finset.range (Y / modulus S + 1))).card :=
      Finset.card_le_card_of_injOn f hBound hf
    _ = _ := by
      rw [Finset.product_eq_sprod, Finset.card_product,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_range]

theorem card_le_sqrt (T : Finset ℕ) (Y : ℕ) (hY : ∀ b ∈ T, b ≤ Y) (S : Finset ℕ)
    (hS : Primes S)
    (hsign : ∀ b ∈ T, ∀ p ∈ S, (b : ZMod p) = 1 ∨ (b : ZMod p) = -1)
    (hD : modulus S ≤ Y ^ 2) :
    (T.card : ℝ) ≤ 2 ^ S.card * (2 * Y / Real.sqrt (modulus S)) := by
  have hPos : 0 < modulus S := Finset.prod_pos fun p hp => (hS p hp).pos
  have hOne : (1 : ℝ) ≤ (modulus S : ℝ) := by
    exact_mod_cast hPos
  have hReal : (0 : ℝ) < (modulus S : ℝ) := zero_lt_one.trans_le hOne
  have hSqrt : 0 < Real.sqrt (modulus S) := Real.sqrt_pos.2 hReal
  have hSqrtD : Real.sqrt (modulus S) ≤ (modulus S : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hOne)
  have hSqrtY : Real.sqrt (modulus S) ≤ (Y : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast hD⟩
  have hQuot : ((Y / modulus S : ℕ) : ℝ) ≤ (Y : ℝ) / (modulus S : ℝ) := by
    apply (le_div_iff₀ hReal).mpr
    exact_mod_cast Nat.div_mul_le_self Y (modulus S)
  have hNat : (T.card : ℝ) ≤ (2 : ℝ) ^ S.card * (((Y / modulus S : ℕ) : ℝ) + 1) := by
    exact_mod_cast card_le T Y hY S hS hsign
  refine hNat.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ (Y : ℝ) / Real.sqrt (modulus S) + (Y : ℝ) / Real.sqrt (modulus S) := add_le_add (hQuot.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hSqrt hSqrtD))
        ((one_le_div hSqrt).mpr hSqrtY)
    _ = _ := by ring

end BPSW.MixResidue
end

/- Adapted from BPSW.MixIncidence in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.MixSpectrum

namespace BPSW.MixIncidence

variable {W : ℕ → Finset ℕ} {Y B : ℕ} {T : Finset ℕ}

set_option maxHeartbeats 470000 in
structure Data (T : Finset ℕ) (W : ℕ → Finset ℕ) (Y B : ℕ) : Prop where
  prime : ∀ b ∈ T, Primes (W b)
  bound : ∀ b ∈ T, b ≤ Y
  prod : ∀ b ∈ T, modulus (W b) ≤ Y^2
  count : ∀ b ∈ T, (W b).card ≤ B
  sign : ∀ b ∈ T, ∀ p ∈ W b, (b : ZMod p) = 1 ∨ (b : ZMod p) = -1

set_option maxHeartbeats 470000 in
noncomputable def links (W : ℕ → Finset ℕ) (T S : Finset ℕ) :=
  T.filter fun b => S ⊆ W b

set_option maxHeartbeats 470000 in
theorem side (h : Data T W Y B) (S : Finset ℕ) :
    ((links W T S).card : ℝ) ≤ 2 ^ S.card * (2 * Y / Real.sqrt (modulus S)) := by
  by_cases hn : (links W T S).Nonempty
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨ht,hs⟩ := Finset.mem_filter.mp hb
    refine MixResidue.card_le_sqrt _ _
      (fun a ha => h.bound a (Finset.mem_filter.mp ha).1) _
      (fun p hp => h.prime b ht p (hs hp))
      (fun a ha p hp => h.sign a (Finset.mem_filter.mp ha).1 p ((Finset.mem_filter.mp ha).2 hp)) ?_
    exact le_trans (Nat.le_of_dvd (Finset.prod_pos fun p hp => (h.prime b ht p hp).pos)
      (Finset.prod_dvd_prod_of_subset _ _ id hs)) (h.prod b ht)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]
    positivity

set_option maxHeartbeats 470000 in
theorem piece (h : Data T W Y B) (S U : Finset ℕ) (hu : U ⊆ S) :
    (((links W T U ×ˢ links W T (S \ U)).card : ℕ) : ℝ) ≤
      2 ^ S.card * ((2 * (Y : ℝ))^2 / Real.sqrt (modulus S)) := by
  rw [Finset.card_product,Nat.cast_mul]
  have hk : modulus U * modulus (S \ U) = modulus S := by
    unfold modulus
    rw [mul_comm,Finset.prod_sdiff hu]
  have he : U.card + (S \ U).card = S.card := by
    rw [add_comm,Finset.card_sdiff_add_card_eq_card hu]
  refine (mul_le_mul (side h U) (side h (S \ U)) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_add,he,div_mul_div_comm,← sq,
    ← Real.sqrt_mul (Nat.cast_nonneg _),← Nat.cast_mul,hk]

set_option maxHeartbeats 470000 in
theorem incidence (h : Data T W Y B) {S : Finset ℕ} (hs : Primes S) :
    ((contain W T (modulus S)).card : ℝ) ≤
      4 ^ S.card * ((2 * (Y : ℝ))^2 / Real.sqrt (modulus S)) := by
  let V (U : Finset ℕ) := links W T U ×ˢ links W T (S \ U)
  have sub : contain W T (modulus S) ⊆ S.powerset.biUnion V := by
    rintro ⟨b,b'⟩ hh
    obtain ⟨hp,hu⟩ := Finset.mem_filter.mp hh
    rw [show (modulus S).primeFactors = S from Nat.primeFactors_prod hs] at hu
    obtain ⟨hb,hb'⟩ := Finset.mem_product.mp hp
    refine Finset.mem_biUnion.mpr ⟨S ∩ W b,Finset.mem_powerset.mpr Finset.inter_subset_left,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb,Finset.inter_subset_right⟩,
      Finset.mem_filter.mpr ⟨hb',?_⟩⟩⟩
    intro p h
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
    exact (Finset.mem_union.mp (hu h1)).resolve_left
      (fun hh => h2 (Finset.mem_inter.mpr ⟨h1,hh⟩))
  calc
    _ ≤ ∑ U ∈ S.powerset, ((V U).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ S.powerset, (2:ℝ) ^ S.card * ((2 * Y)^2 / Real.sqrt (modulus S)) :=
      Finset.sum_le_sum fun U hU => piece h S U (Finset.mem_powerset.mp hU)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,
        ← mul_assoc,← mul_pow]
      norm_num

end BPSW.MixIncidence
end

/- Adapted from BPSW.MixCommon in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.MixSpectrum BPSW.MixIncidence

namespace BPSW.MixCommon

variable {W : ℕ → Finset ℕ} {Y B : ℕ} {T : Finset ℕ}

theorem shared (h : Data T W Y B) {w : ℕ} (hw : ∀ b ∈ T, ∀ p ∈ W b, w ≤ p)
    (hw' : 0 < w) :
    (common W T).card ≤ T.card * (B * (2 * (Y / w + 1))) := by
  let V (p : ℕ) := links W T {p}
  let U (b : ℕ) := (W b).biUnion V
  have hn (b) (hb : b ∈ T) : (U b).card ≤ B * (2 * (Y / w + 1)) := by
    refine le_trans (Finset.card_biUnion_le_card_mul (W b) V _ ?_)
      (Nat.mul_le_mul_right _ (h.count b hb))
    intro p hp
    have hh := MixResidue.card_le (V p) Y (fun a ha => h.bound a (Finset.mem_filter.mp ha).1)
      {p} (by simpa only [Primes, Finset.mem_singleton, forall_eq] using h.prime b hb p hp)
      (fun a ha q hq => h.sign a (Finset.mem_filter.mp ha).1 q ((Finset.mem_filter.mp ha).2 hq))
    simp only [Finset.card_singleton,pow_one,modulus,Finset.prod_singleton] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.div_le_div_left (hw b hb p hp) hw') _))
  let D (b : ℕ) := ({b} : Finset ℕ) ×ˢ U b
  refine le_trans (Finset.card_le_card ?_) (Finset.card_biUnion_le_card_mul T D _ ?_)
  · rintro ⟨b,b'⟩ hh
    obtain ⟨ht,hd⟩ := Finset.mem_filter.mp hh
    obtain ⟨hb,hb'⟩ := Finset.mem_product.mp ht
    obtain ⟨p,hp,hp'⟩ := Finset.not_disjoint_iff.mp hd
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hb',Finset.singleton_subset_iff.mpr hp'⟩⟩⟩⟩
  · intro b hb
    simpa only [D,Finset.card_product,Finset.card_singleton,one_mul] using hn b hb

open BPSW.WordRange BPSW.TestSpectrum

variable {ι β κ : Type*} [Fintype ι] [Nonempty ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

noncomputable def fee (B Y : ℕ) (F : ℝ) :=
  F ^ (21/100 : ℝ) * (4 ^ (B+B) * ((2 * (Y:ℝ))^2 / Real.sqrt F))

theorem window (h : Data T W Y B) {J : ℕ} (hJ : 0 < J)
    (hmax : 1000 * log J ≤ log P.X) (v : Window P.X) :
    (((exceptional P W T J v).biUnion (contain W T)).card : ℝ) ≤ fee B Y v.F := by
  let E := exceptional P W T J v
  let C := (4 : ℝ) ^ (B+B) * ((2 * (Y:ℝ))^2 / Real.sqrt v.F)
  have he (n) (hn : n ∈ E) : ((contain W T n).card : ℝ) ≤ C := by
    obtain ⟨hi,hlo,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨b,b'⟩,hp,hsub⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨hb,hb'⟩ := Finset.mem_product.mp hp
    have hu : S ⊆ W b ∪ W b' := Finset.mem_powerset.mp hsub
    have hprime : Primes S := fun p hh => (Finset.mem_union.mp (hu hh)).elim
      (h.prime b hb p) (h.prime b' hb' p)
    have hcard := (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (h.count b hb) (h.count b' hb')))
    refine (incidence h hprime).trans ?_
    have hv := zero_lt_one.trans_le v.one
    unfold C
    gcongr
    norm_num
  calc
    _ ≤ ∑ n ∈ E, ((contain W T n).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ E, C := Finset.sum_le_sum he
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (MixSpectrum.card P W hJ hmax T v) (by unfold C; positivity)

theorem bound [Fintype κ] (h : Data T W Y B) {w : ℕ} (hw : ∀ b ∈ T, ∀ p ∈ W b, w ≤ p)
    (hw' : 0 < w) {J : ℕ} (hJ : 0 < J) (hmax : 1000 * log J ≤ log P.X)
    (v : κ → Window P.X) :
    ((bad P W T J v).card : ℝ) ≤
      (↑(T.card * (B * (2 * (Y / w + 1))) : ℕ) : ℝ) + ∑ i, fee B Y (v i).F := by
  let V (i) := (exceptional P W T J (v i)).biUnion (contain W T)
  have he : (bad P W T J v).card ≤ (common W T).card + ∑ i, (V i).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hh : ((bad P W T J v).card : ℝ) ≤ ((common W T).card : ℝ) + ∑ i, ((V i).card : ℝ) :=
    by exact_mod_cast he
  exact hh.trans (add_le_add (Nat.cast_le.mpr (shared h hw hw'))
    (Finset.sum_le_sum fun i _ => window P h hJ hmax (v i)))

end BPSW.MixCommon
end

/- Adapted from BPSW.MixInput in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MixSpectrum BPSW.MixIncidence BPSW.MixSuccess BPSW.MixBucket

namespace BPSW.MixInput

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} {P : Population ι l d}
    {W : ℕ → Finset ℕ} {Y B J m w : ℕ} {T : Finset ℕ}

set_option maxHeartbeats 470000 in
theorem fee_le (B Y : ℕ) {w F : ℝ} (hw : 0 < w) (hf : w ≤ F) :
    MixCommon.fee B Y F ≤
      4 ^ (B+B) * (2 * (Y:ℝ))^2 * w ^ (-29/100 : ℝ) := by
  have hp := hw.trans_le hf
  have he : MixCommon.fee B Y F =
      4 ^ (B+B) * (2 * (Y:ℝ))^2 * F ^ (-29/100 : ℝ) := by
    unfold MixCommon.fee
    rw [show (-29/100 : ℝ) = 21/100 - 1/2 by norm_num,Real.rpow_sub hp,
      Real.sqrt_eq_rpow]
    ring
  exact he.trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hw hf (by norm_num)) (by positivity))

set_option maxHeartbeats 470000 in
noncomputable def budget (T : Finset ℕ) (B Y w n : ℕ) : ℝ :=
  (↑(T.card * (B * (2 * (Y / w + 1))) : ℕ) : ℝ) +
    (↑(n+1 : ℕ) : ℝ) * (4 ^ (B+B) * (2 * (Y:ℝ))^2 * (w:ℝ) ^ (-29/100 : ℝ))

set_option maxHeartbeats 470000 in
theorem build [Nonempty ι] (h : Data T W Y B)
    (r : ∀ a, ℕ → (ZMod (modulus (W a)))ˣ)
    (hr : ∀ b ∈ T, ∀ i, (r b (P.b i) : ZMod (modulus (W b))) = P.b i)
    (hw : ∀ b ∈ T, ∀ p ∈ W b, w ≤ p) (hw' : 0 < w)
    (hm : m < J) (hJ : J ≤ P.qmax) (hmax : 1000 * log J ≤ log P.X)
    (t : ℕ → ℝ) (ht : ∀ j ∈ Finset.Ioc m J, 0 < t j)
    (hlower : 100 * log 2 ≤ log w / 3) (hsep : 100 * log P.X ≤ log w) (n : ℕ)
    (hcap : 23 * log ((2:ℝ)^n * w) / (10 * log P.X) + 1 ≤ (P.X : ℝ) ^ (1 / 200 : ℝ))
    (hbig : (Y:ℝ)^4 ≤ 2^n * w) :
    ∃ U : Input P r T m J, U.C = cap Y B J ∧ U.t = t ∧
      (U.D.card : ℝ) ≤ budget T B Y w n := by
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw'
  have hw0 := zero_lt_one.trans_le hw1
  obtain ⟨v,hv,hcov⟩ := TestWindow.exists_dyadic P.hX hw1 hlower hsep n hcap
  have hcov' := MixBucket.cover (P := P) h.prime h.prod (F := (w:ℝ))
    (fun b hb p hp => Nat.cast_le.mpr (hw b hb p hp)) v
    (fun z hz hz' => hcov z hz (hz'.trans hbig))
  let D := bad P W T J v
  let U : Input P r T m J := {
    D := D
    C := cap Y B J
    t := t
    pos := ht
    lt := hm
    max := hJ
    card := fun j hj b hb => MixBucket.count (W := W) (h.prime b hb)
      (h.count b hb) (h.prod b hb) ((Nat.zero_le m).trans_lt (Finset.mem_Ioc.mp hj).1)
    reg := fun j hj => regular_of_windows P W r h.prime hr v hcov'
      ((Nat.zero_le m).trans_lt (Finset.mem_Ioc.mp hj).1) (Finset.mem_Ioc.mp hj).2 }
  refine ⟨U,rfl,rfl,?_⟩
  have hh := MixCommon.bound P h hw hw' ((Nat.zero_le m).trans_lt hm) hmax v
  refine hh.trans (add_le_add le_rfl ?_)
  let C := (4:ℝ) ^ (B+B) * (2 * Y)^2 * (w:ℝ) ^ (-29/100 : ℝ)
  calc
    _ ≤ ∑ _i : Fin (n+1), C := by
      refine Finset.sum_le_sum fun i _ => fee_le B Y hw0 ?_
      rw [hv]
      exact le_mul_of_one_le_left hw0.le (one_le_pow₀ (by norm_num))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

end BPSW.MixInput
end

/- Adapted from BPSW.CutExperiment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordRange
open BPSW.MasterExperiment BPSW.MasterAssembly BPSW.MasterAverage
open BPSW.CutSample BPSW.MixSuccess BPSW.WordLabels

namespace BPSW.CutExperiment

variable {ι β κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {M : Finset β} {d : ℕ} [NeZero d] {l : Labels M} {P : Population ι l d}
    {T : Finset ℕ} {R : ℕ → ℕ} [∀ b, NeZero (R b)]
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J L H : ℕ}

set_option maxHeartbeats 560000 in
structure Plan (U : Input P r T m J) (A : κ → Band P) (L H : ℕ) where
  F : Finset ℕ
  nonempty : F.Nonempty
  primes : Primes F
  disj : Disjoint F l.S
  size : ∀ i ∈ F, i ≤ P.X
  p : ℕ → ℝ
  q : ℕ → ℝ
  factor : ∀ i, P.p (l.tag i) = p i * q i
  rate : ℝ
  hrate : 0 ≤ rate
  hrate1 : rate ≤ 1
  bounds : ∀ i ∈ l.S, 0 ≤ p i ∧ p i ≤ 1
  thin : ∀ i ∈ l.S, 0 ≤ q i ∧ q i ≤ rate
  θ : ℝ
  hθ : 0 ≤ θ
  a : ℕ
  ha : 1 ≤ a
  hp : ∀ i ∈ l.S, p i * (i : ℝ) ≤ a
  hw : 2 ≤ P.w
  K : ℕ
  j : ℕ
  u : ℕ
  hpow : P.X ^ j ≤ P.w ^ u
  diag : P.X ^ K * j ^ j ≤ (Fintype.card ↥F) ^ j
  Z : ℕ
  hZ : 0 < Z
  t : ℕ
  B : ℕ
  h : ℕ
  s : ℕ
  Y : ℕ
  hR : ∀ b, R b ≤ Y
  gap : Z * ((d * 1 * Y ^ s) * (2 ^ (2 * j) * (1 + 2 ^ u * a ^ K))) < t ^ (h*s)
  g : ℕ
  N : ℕ
  k : ℕ
  step : ℕ
  e : ℝ
  quota : ℝ
  hq : 0 ≤ quota
  hB : 0 < B
  hD : P.k ≤ B
  hbin : (∑ i ∈ Finset.range (P.k + 1), B.choose i) < g
  hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F
  lower : (T.card : ℝ) * rate ^ step * ((N - 1 : ℕ) : ℝ) <
    (θ - ((h*s : ℕ) : ℝ) * rate / ((k + 1 : ℕ) : ℝ)) * quota
  need : B ^ h * g ≤ (B - P.k) ^ h * N
  base : Finset β → Prop
  cover : WordGap.covers A L H
  fits : ∀ a ∈ M.powerset, base a → ∀ j, WordRange.fits (A j) a
  mass : θ + (∑ i ∈ l.S, p i) / ((K : ℝ)+1) + 1 / Z ≤
    chance M P.p base - (∑ j, Real.sqrt (cost (A j))) -
      (∑ j ∈ Finset.Ioc m J, fee U j)
  supply : ∀ a ∈ M.powerset, base a → ∀ X : Finset ℕ,
    X.card < h*s → (X ∩ high l a).card ≤ k →
    ∃ c : Cut P a, Nonempty (Old U F X c L H step t e quota)

variable {U : Input P r T m J} {A : κ → Band P} (G : Plan U A L H)

set_option maxHeartbeats 560000 in
def event (sel : Finset ℕ) : Prop :=
  ∃ a ∈ M.powerset, G.base a ∧ both U L H a ∧ high l a = sel

set_option maxHeartbeats 560000 in
theorem success :
    G.θ + (∑ i ∈ l.S, G.p i) / ((G.K : ℝ)+1) + 1 / G.Z ≤
      chance l.S (fun i => G.p i * G.q i) (event G) := by
  have he := MixSuccess.project U G.cover G.base G.fits (event G)
    (fun a ha hb hh => ⟨a,ha,hb,hh,rfl⟩)
  rw [show (fun i => P.p (l.tag i)) = (fun i => G.p i * G.q i) from funext G.factor] at he
  exact G.mass.trans he

omit [Nonempty ι] in
set_option maxHeartbeats 560000 in
theorem interpret (S : Finset ℕ) (hS : S ⊆ l.S)
    (he : G.θ ≤ chance S G.q (event G)) :
    ∃ b : ℕ → (ZMod (modulus S))ˣ,
      (∀ i ∈ G.F, (b i : ZMod (modulus S)) = i) ∧
      Nonempty (Draw G.F (modulus S) b G.t (G.h*G.s) (d * 1 * G.Y ^ G.s) d R) := by
  have hp : Primes S := fun p h => l.prime p (hS h)
  have hc (i) (hi : i ∈ G.F) : i.Coprime (modulus S) :=
    MasterLaw.coprime_product hp (G.primes i hi)
      (fun hh => Finset.disjoint_left.mp G.disj hi (hS hh))
  let b (i : ℕ) := if hi : i ∈ G.F then ZMod.unitOfCoprime i (hc i hi) else 1
  have hb (i) (hi : i ∈ G.F) : (b i : ZMod (modulus S)) = i := by
    rw [show b i = ZMod.unitOfCoprime i (hc i hi) from dif_pos hi,ZMod.coe_unitOfCoprime]
  refine ⟨b,hb,?_⟩
  letI : NeZero (modulus ∅) := ⟨by simp [modulus]⟩
  rw [show (1:ℕ) = modulus ∅ by simp [modulus]]
  refine MasterDraw.of_event hp b P.v emptyUnit r T (event G) G.q
    G.hR G.hB G.hD G.hbin G.hsmall G.hrate G.hrate1 G.hq
    (fun i hi => G.thin i (hS hi)) he G.lower G.need ?_
  intro sel hsel hs X hX hi
  obtain ⟨a,ha,hh,hg,rfl⟩ := hs
  obtain ⟨c,⟨o⟩⟩ := G.supply a ha hh X hX hi
  exact ready_of_old hp b hb o hg hsel

include G in
set_option maxHeartbeats 560000 in
theorem experiment : Nonempty Experiment := by
  refine ⟨{
    F := G.F
    nonempty := G.nonempty
    labels := l.S
    primes := G.primes
    high := l.prime
    disj := G.disj
    p := G.p
    q := G.q
    event := event G
    θ := G.θ
    a := G.a
    X := P.X
    z := P.w
    k := G.K
    j := G.j
    L := G.u
    cost := d * 1 * G.Y ^ G.s
    M := G.Z
    t := G.t
    n := G.h*G.s
    hθ := G.hθ
    hM := G.hZ
    bounds := G.bounds
    thinBounds := fun i hi => ⟨(G.thin i hi).1,(G.thin i hi).2.trans G.hrate1⟩
    size := G.size
    hX := Nat.zero_lt_of_lt P.hX
    hz := G.hw
    hpow := G.hpow
    ha := G.ha
    hp := fun i hi => ⟨(P.hs i hi).1,(P.hs i hi).2,G.hp i hi⟩
    diag := G.diag
    gap := G.gap
    success := success G
    interpret := ?_ }⟩
  intro S hs _ he
  obtain ⟨b,hb,h⟩ := interpret G S hs he
  exact ⟨b,d,inferInstance,R,inferInstance,hb,h⟩

include G in
set_option maxHeartbeats 560000 in
theorem not_correct_ss : ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  obtain ⟨m'⟩ := experiment G
  obtain ⟨g⟩ := exists_assembly m'
  exact not_correct_ss_of_assembly g

end BPSW.CutExperiment
end

/- Adapted from BPSW.SieveRough in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.MixIncidence

namespace BPSW.SieveRough

variable {z a p X Y B : ℕ} {T : Finset ℕ}

set_option maxHeartbeats 440000 in
def factors (T : Finset ℕ) (z a : ℕ) :=
  if a ∈ T then (a^2-1).primeFactors.filter (fun p => z < p) else ∅

set_option maxHeartbeats 440000 in
theorem mem (h : p ∈ factors T z a) :
    a ∈ T ∧ p.Prime ∧ p ∣ a^2-1 ∧ z < p := by
  by_cases ha : a ∈ T
  · rw [factors,if_pos ha] at h
    obtain ⟨hp,hz⟩ := Finset.mem_filter.mp h
    exact ⟨ha,(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1,hz⟩
  · simp [factors,ha] at h

set_option maxHeartbeats 440000 in
theorem prime (T : Finset ℕ) (z a : ℕ) : Primes (factors T z a) :=
  fun _ hp => (mem hp).2.1

set_option maxHeartbeats 440000 in
abbrev R (T : Finset ℕ) (z a : ℕ) := modulus (factors T z a)

set_option maxHeartbeats 440000 in
theorem eq (ha : a ∈ T) : R T z a = SieveSplit.rough (a^2-1) z := by
  unfold R modulus SieveSplit.rough
  rw [factors,if_pos ha]

set_option maxHeartbeats 440000 in
theorem nonzero (T : Finset ℕ) (z a : ℕ) : NeZero (R T z a) :=
  ⟨(MasterLaw.squarefree (prime T z a)).ne_zero⟩

set_option maxHeartbeats 440000 in
theorem bounded (z : ℕ) (hY : 0 < Y) (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) (a : ℕ) :
    R T z a ≤ Y^2 := by
  by_cases ha : a ∈ T
  · have hd : R T z a ∣ a^2-1 := by
      rw [eq ha]
      exact (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _)
    have hh := hT a ha
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ hh.1 (by decide : 2 ≠ 0))) hd).trans
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hh.2 _))
  · simpa only [R,modulus,factors,if_neg ha,Finset.prod_empty] using (Nat.one_le_pow 2 Y hY)

set_option maxHeartbeats 440000 in
theorem data (hY : 0 < Y) (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) (hz : 1 < z) (hb : Y^2 ≤ z^B) :
    Data T (factors T z) Y B := by
  refine ⟨fun a _ => prime T z a,fun a ha => (hT a ha).2,fun a _ => bounded z hY hT a,?_,?_⟩
  · intro a _
    have hh := Finset.pow_card_le_prod (factors T z a) (fun p => p) z
      (fun p hp => (mem hp).2.2.2.le)
    exact (Nat.pow_le_pow_iff_right hz).mp (hh.trans ((bounded z hY hT a).trans hb))
  · intro a ha p hp
    have hu := mem hp
    letI : Fact p.Prime := ⟨hu.2.1⟩
    have he := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 a (hT a ha).1.le)).mpr hu.2.2.1
    apply sq_eq_one_iff.mp
    simpa only [Nat.cast_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he.symm

set_option maxHeartbeats 440000 in
theorem rough (h : Data T (factors T z) Y B) (a : ℕ) (ha : a ∈ T) :
    Squarefree (R T z a) ∧ (R T z a).primeFactors.card ≤ B ∧ R T z a ≤ Y^2 := by
  have he : (R T z a).primeFactors = factors T z a := Nat.primeFactors_prod (prime T z a)
  exact ⟨MasterLaw.squarefree (prime T z a),he.symm ▸ h.count a ha,h.prod a ha⟩

set_option maxHeartbeats 440000 in
noncomputable def rep (T : Finset ℕ) (z a i : ℕ) : (ZMod (R T z a))ˣ :=
  if h : i.Coprime (R T z a) then ZMod.unitOfCoprime i h else 1

set_option maxHeartbeats 440000 in
theorem lift (T : Finset ℕ) (a : ℕ) {i : ℕ} (hi : i.Prime) (hz : i ≤ z) :
    (rep T z a i : ZMod (R T z a)) = i := by
  have hc : i.Coprime (R T z a) := by
    refine MasterLaw.coprime_product (prime T z a) hi (fun hin => ?_)
    exact (not_lt.mpr hz) (mem hin).2.2.2
  rw [rep,dif_pos hc,ZMod.coe_unitOfCoprime]

end BPSW.SieveRough
end

/- Adapted from BPSW.HitMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.HitMoment

variable {ι β : Type*}

noncomputable def points (I : Finset ι) (labels : ι → Finset β) (a : Finset β) : Finset ι :=
  I.filter fun i => labels i ⊆ a

noncomputable def second (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, ∏ r ∈ labels i ∪ labels j, p r

private theorem expectation_contains (M U : Finset β) (p : β → ℝ) (h : U ⊆ M) :
    expectation M p (fun a => if U ⊆ a then 1 else 0) = ∏ r ∈ U, p r := by
  simpa only [expectation, Finset.sum_filter, mul_ite, mul_one, mul_zero] using
    MasterThinning.sum_containing_eq_prod M U p h

private theorem expectation_sum (M : Finset β) (p : β → ℝ) (I : Finset ι)
    (f : ι → Finset β → ℝ) :
    expectation M p (fun a => ∑ i ∈ I, f i a) = ∑ i ∈ I, expectation M p (f i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

private theorem points_card (I : Finset ι) (labels : ι → Finset β) (a : Finset β) :
    ((points I labels a).card : ℝ) = ∑ i ∈ I, if labels i ⊆ a then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [points]

private theorem points_card_sq (I : Finset ι) (labels : ι → Finset β) (a : Finset β) :
    ((points I labels a).card : ℝ) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, if labels i ∪ labels j ⊆ a then 1 else 0 := by
  rw [points_card, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : labels i ⊆ a <;> by_cases hj : labels j ⊆ a <;>
    simp [Finset.union_subset_iff, hi, hj]

theorem mean (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    expectation M p (fun a => ((points I labels a).card : ℝ)) =
      ∑ i ∈ I, ∏ r ∈ labels i, p r := by
  simp only [points_card, expectation_sum]
  exact Finset.sum_congr rfl fun i hi => expectation_contains M (labels i) p (h i hi)

theorem sq (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    expectation M p (fun a => ((points I labels a).card : ℝ) ^ 2) = second I labels p := by
  simp only [points_card_sq, expectation_sum, second]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_congr rfl fun j hj =>
    expectation_contains M (labels i ∪ labels j) p (Finset.union_subset (h i hi) (h j hj))

theorem variance (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    expectation M p (fun a =>
      (((points I labels a).card : ℝ) - (∑ i ∈ I, ∏ r ∈ labels i, p r)) ^ 2) =
      second I labels p - (∑ i ∈ I, ∏ r ∈ labels i, p r) ^ 2 := by
  let μ := ∑ i ∈ I, ∏ r ∈ labels i, p r
  let c (a : Finset β) : ℝ := (points I labels a).card
  let w := bernoulliWeight M p
  have hs : (∑ a ∈ M.powerset, w a * (c a) ^ 2) = second I labels p := sq M I labels p h
  have hm : (∑ a ∈ M.powerset, w a * c a) = μ := mean M I labels p h
  have hw : (∑ a ∈ M.powerset, w a) = 1 := total M p
  have hExpand (a : Finset β) :
      w a * (c a - μ) ^ 2 = w a * (c a) ^ 2 - (w a * c a) * (2 * μ) + w a * μ ^ 2 := by
    ring
  change (∑ a ∈ M.powerset, w a * (c a - μ) ^ 2) = second I labels p - μ ^ 2
  simp_rw [hExpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hs, hm, hw]
  ring

end BPSW.HitMoment
end

/- Adapted from BPSW.HitSpread in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitMoment BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.HitSpread

variable {ι β : Type*}

noncomputable def fibre (labels : ι → Finset β) (I : Finset ι) (r : β) :=
  I.filter fun i => r ∈ labels i

noncomputable def spread (M : Finset β) (labels : ι → Finset β) (I : Finset ι) (p : β → ℝ) :=
  ∑ r ∈ M, second (fibre labels I r) labels p

noncomputable def energy (M : Finset β) (labels : ι → Finset β) (B : Finset ι) : ℝ :=
  ∑ r ∈ M, ((fibre labels B r).card : ℝ)^2

theorem mean_energy (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    expectation M p (fun a => energy M labels (points I labels a)) = spread M labels I p := by
  have he (r : β) (a : Finset β) :
      fibre labels (points I labels a) r = points (fibre labels I r) labels a := by
    ext i
    simp only [fibre,points,Finset.mem_filter]
    tauto
  unfold expectation energy spread
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ =>
    HitMoment.sq M (fibre labels I r) labels p (fun i hi => h i (Finset.mem_filter.mp hi).1)

theorem second_le (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) (hp : ∀ r ∈ M, 0 ≤ p r) :
    second I labels p ≤ (∑ i ∈ I, ∏ r ∈ labels i, p r)^2 + spread M labels I p := by
  let f (i j : ι) := ∏ r ∈ labels i ∪ labels j, p r
  let g (i j : ι) (r : β) := if r ∈ labels i then if r ∈ labels j then f i j else 0 else 0
  have pos (i) (hi : i ∈ I) (j) (hj : j ∈ I) : 0 ≤ f i j :=
    Finset.prod_nonneg fun r hr => hp r (Finset.union_subset (h i hi) (h j hj) hr)
  have he : spread M labels I p = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ M, g i j r := by
    unfold spread
    simp_rw [second,fibre,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ labels i <;> simp [g,f,hr]
  rw [he,pow_two,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hn (r) (_ : r ∈ M) : 0 ≤ g i j r :=
    ite_nonneg (ite_nonneg (pos i hi j hj) le_rfl) le_rfl
  by_cases hd : Disjoint (labels i) (labels j)
  · rw [Finset.prod_union hd]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  obtain ⟨r,hri,hrj⟩ := Finset.not_disjoint_iff.mp hd
  refine le_add_of_nonneg_of_le (mul_nonneg
    (Finset.prod_nonneg fun r hr => hp r (h i hi hr))
    (Finset.prod_nonneg fun r hr => hp r (h j hj hr))) ?_
  exact (show f i j = g i j r by simp [g,hri,hrj]).trans_le
    (Finset.single_le_sum hn (h i hi hri))

noncomputable def trim (labels : ι → Finset β) (B : Finset ι) (D : ℕ) :=
  B.filter fun i => ∀ r ∈ labels i, (fibre labels B r).card ≤ D

theorem degree (labels : ι → Finset β) (B : Finset ι) (D : ℕ) (r : β) :
    (fibre labels (trim labels B D) r).card ≤ D := by
  by_cases hn : (fibre labels (trim labels B D) r).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hi
    have hh := (Finset.mem_filter.mp ht).2 r hr
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans hh
  · simpa only [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty] using Nat.zero_le D

theorem removed (M : Finset β) (labels : ι → Finset β) (B : Finset ι) (D : ℕ)
    (h : ∀ i ∈ B, labels i ⊆ M) :
    (((B \ trim labels B D).card : ℝ) * (D + 1 : ℝ)) ≤ energy M labels B := by
  let V := M.filter fun r => D < (fibre labels B r).card
  have sub : B \ trim labels B D ⊆ V.biUnion (fibre labels B) := by
    intro i hi
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hi
    have hn' : ¬ ∀ r ∈ labels i, (fibre labels B r).card ≤ D :=
      fun hh => hn (Finset.mem_filter.mpr ⟨hb,hh⟩)
    push Not at hn'
    obtain ⟨r,hr,hd⟩ := hn'
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr ⟨h i hb hr,hd⟩,
      Finset.mem_filter.mpr ⟨hb,hr⟩⟩
  have hc : ((B \ trim labels B D).card : ℝ) ≤ ∑ r ∈ V, ((fibre labels B r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (D : ℝ) + 1)).trans ?_
  rw [Finset.sum_mul]
  have hv : V ⊆ M := Finset.filter_subset _ _
  unfold energy
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hv
    (fun _ _ _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro r hr
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show D + 1 ≤ (fibre labels B r).card from (Finset.mem_filter.mp hr).2)) (Nat.cast_nonneg _)

end BPSW.HitSpread
end

/- Adapted from BPSW.HitOverlap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitMoment BPSW.HitSpread

namespace BPSW.HitOverlap

variable {ι β : Type*}

theorem pairs (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) :
    spread M labels I p = ∑ i ∈ I, ∑ j ∈ I, ((labels i ∩ labels j).card : ℝ) *
      (∏ r ∈ labels i ∪ labels j, p r) := by
  let f (i j : ι) := ∏ r ∈ labels i ∪ labels j, p r
  let g (i j : ι) (r : β) := if r ∈ labels i then if r ∈ labels j then f i j else 0 else 0
  have he : spread M labels I p = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ M, g i j r := by
    unfold spread
    simp_rw [second,fibre,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ labels i <;> simp [g,f,hr]
  rw [he]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  have hi' : M.filter (fun r => r ∈ labels i) = labels i := by
    ext r
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun hr => h i hi hr)
  unfold g
  rw [← Finset.sum_filter,hi',← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hi'' : (labels i).filter (fun r => r ∈ labels j) = labels i ∩ labels j := by
    ext r
    simp
  rw [hi'']

noncomputable def term (labels : ι → Finset β) (p : β → ℝ) (i j : ι) : ℝ :=
  ((labels i ∩ labels j).card : ℝ) / (∏ r ∈ labels i ∩ labels j, p r)

theorem spread_le (M : Finset β) (I : Finset ι) (labels : ι → Finset β) (p : β → ℝ)
    (h : ∀ i ∈ I, labels i ⊆ M) {ρ : ℝ} (hρ : 0 < ρ)
    (hm : ∀ i ∈ I, (∏ r ∈ labels i, p r) = ρ) (D : ℕ) (hd : ∀ i ∈ I, (labels i).card ≤ D) :
    spread M labels I p ≤ I.card * ((D:ℝ) * ρ) +
      ρ^2 * ∑ i ∈ I, ∑ j ∈ I.erase i, term labels p i j := by
  have hc : I.card * ((D:ℝ) * ρ) = ∑ _i ∈ I, (D:ℝ) * ρ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [pairs M I labels p h,hc,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.add_sum_erase _ _ hi,Finset.inter_self,Finset.union_self,hm i hi,Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i hi)) hρ.le) ?_
  refine Finset.sum_le_sum fun j hj => le_of_eq ?_
  have hp : (∏ r ∈ labels i ∪ labels j, p r) * (∏ r ∈ labels i ∩ labels j, p r) = ρ ^ 2 := by
    rw [Finset.prod_union_inter,hm i hi,hm j (Finset.mem_of_mem_erase hj),pow_two]
  have hn := right_ne_zero_of_mul (hp.trans_ne (pow_ne_zero _ hρ.ne'))
  rw [term,← hp,mul_assoc,mul_div_cancel₀ _ hn,mul_comm]

end BPSW.HitOverlap
end

/- Adapted from BPSW.HitPool in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitSpread BPSW.HitOverlap

namespace BPSW.HitPool

variable {ι : Type*}

noncomputable def links (I : Finset ι) (w : ι → Finset ℕ) (r : ℕ) :=
  (fibre w I r).card

theorem count (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (q : ℕ → ℝ)
    (h : ∀ i ∈ I, w i ⊆ S) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ w i ∩ w j, q r) =
      ∑ r ∈ S, (links I w r : ℝ)^2 * q r := by
  let f (i j : ι) (r : ℕ) := if r ∈ w i ∩ w j then q r else 0
  have he (i) (hi : i ∈ I) (j) : (∑ r ∈ w i ∩ w j, q r) = ∑ r ∈ S, f i j r := by
    have hh : S.filter (fun r => r ∈ w i ∩ w j) = w i ∩ w j := by
      ext r
      exact Finset.mem_filter.trans (and_iff_right_of_imp fun hr => h i hi (Finset.mem_inter.mp hr).1)
    unfold f
    rw [← Finset.sum_filter,hh]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ S, f i j r := Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl fun j _ => he i hi j
    _ = ∑ r ∈ S, ∑ i ∈ I, ∑ j ∈ I, f i j r := by
      rw [Finset.sum_comm (s := S)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      let V := fibre w I r
      calc
        _ = ∑ _i ∈ V, ∑ _j ∈ V, q r := by
          unfold V fibre
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hr : r ∈ w i
          · simp only [f,Finset.mem_inter,hr,true_and,if_true,Finset.sum_filter]
            exact Finset.sum_congr rfl fun j _ => by by_cases hj : r ∈ w j <;> simp [hj]
          · simp [f,hr]
        _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,links,V,pow_two,mul_assoc]

theorem price (S : Finset ℕ) (p : ℕ → ℝ) {η : ℝ} (he : 0 ≤ η) (he' : η ≤ 1)
    (hp : ∀ r ∈ S, 0 ≤ p r) (hl : ∀ r ∈ S, 1 / p r ≤ η * r)
    {D : ℕ} (hd : S.card ≤ D) :
    (S.card : ℝ) / (∏ r ∈ S, p r) ≤
      (∑ r ∈ S, 1 / p r) + D * η^2 * (∏ r ∈ S, (r : ℝ)) := by
  by_cases hs : S.card = 0
  · rw [Finset.card_eq_zero.mp hs]
    simp
    positivity
  by_cases h1 : S.card = 1
  · obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.card_singleton,Nat.cast_one,Finset.prod_singleton,Finset.sum_singleton]
    exact le_add_of_nonneg_right (by positivity)
  have he2 : (2 : ℕ) ≤ S.card := by omega
  have hh : (1:ℝ) / (∏ r ∈ S, p r) ≤ η^2 * (∏ r ∈ S, (r:ℝ)) := by
    calc
      _ = ∏ r ∈ S, 1 / p r := by rw [Finset.prod_div_distrib,Finset.prod_const_one]
      _ ≤ ∏ r ∈ S, η * r :=
        Finset.prod_le_prod₀ (fun r hr => div_nonneg zero_le_one (hp r hr)) hl
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_const]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he he' he2) (by positivity)
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun r hr => div_nonneg zero_le_one (hp r hr)) ?_
  rw [mul_assoc,← mul_one_div]
  exact mul_le_mul (Nat.cast_le.mpr hd) hh
    (div_nonneg zero_le_one (Finset.prod_nonneg hp)) (Nat.cast_nonneg _)

noncomputable def overlap (I : Finset ι) (w : ι → Finset ℕ) :=
  ∑ i ∈ I, ∑ j ∈ I.erase i, ∏ r ∈ w i ∩ w j, (r : ℝ)

theorem bound (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    (h : ∀ i ∈ I, w i ⊆ S) {η : ℝ} (he : 0 ≤ η) (he' : η ≤ 1)
    (hp : ∀ r ∈ S, 0 ≤ p r) (hl : ∀ i ∈ I, ∀ r ∈ w i, 1 / p r ≤ η * r)
    {D : ℕ} (hd : ∀ i ∈ I, (w i).card ≤ D) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, term w p i j) ≤
      (∑ r ∈ S, (links I w r : ℝ)^2 * (1 / p r)) + D * η^2 * overlap I w := by
  rw [← count S I w (fun r => 1 / p r) h,overlap,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  have hs : (∑ j ∈ I.erase i, ∑ r ∈ w i ∩ w j, 1 / p r) ≤ ∑ j ∈ I, ∑ r ∈ w i ∩ w j, 1 / p r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ hr => div_nonneg zero_le_one (hp _ (h i hi (Finset.mem_inter.mp hr).1))
  refine le_trans ?_ (add_le_add hs le_rfl)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold term
  rw [show (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat from Subsingleton.elim _ _]
  exact price (w i ∩ w j) p he he'
    (fun r hr => hp _ (h i hi (Finset.mem_inter.mp hr).1))
    (fun r hr => hl i hi r (Finset.mem_inter.mp hr).1)
    ((Finset.card_le_card Finset.inter_subset_left).trans (hd i hi))

end BPSW.HitPool
end

/- Adapted from BPSW.HitCoins in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.TestSpectrum BPSW.WordLabels

namespace BPSW.HitCoins

variable {ι : Type*}

noncomputable def bits (S : Finset ℕ) (I : Finset ι) : Finset (ℕ ⊕ ι) :=
  S.image Sum.inl ∪ I.image Sum.inr

noncomputable def setup {S : Finset ℕ} (hS : Primes S) (I : Finset ι) : Labels (bits S I) where
  S := S
  prime := hS
  tag := Sum.inl
  r := Sum.elim id (fun _ => 1)
  left := fun _ => rfl
  mem := fun _ hr => Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hr)

noncomputable def labels (w : ι → Finset ℕ) (i : ι) : Finset (ℕ ⊕ ι) :=
  insert (Sum.inr i) ((w i).image Sum.inl)

noncomputable def prob (w : ι → Finset ℕ) (p : ℕ → ℝ) (ρ : ℝ) : ℕ ⊕ ι → ℝ :=
  Sum.elim p (fun i => ρ / ∏ r ∈ w i, p r)

private theorem coin_notMem_prime_image (w : ι → Finset ℕ) (i : ι) :
    (Sum.inr i : ℕ ⊕ ι) ∉ (w i).image Sum.inl := by
  simp [Finset.mem_image]

theorem subset (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (i : ι)
    (hi : i ∈ I) (hw : w i ⊆ S) : labels w i ⊆ bits S I := by
  intro b hb
  rcases Finset.mem_insert.mp hb with he | hb
  · subst b
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hi)
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl (hw hr))

theorem high_eq {S : Finset ℕ} (hS : Primes S) (I : Finset ι)
    (w : ι → Finset ℕ) (i : ι) (hw : w i ⊆ S) :
    high (setup hS I) (labels w i) = w i := by
  ext r
  rw [mem_high]
  change r ∈ S ∧ (Sum.inl r : ℕ ⊕ ι) ∈ labels w i ↔ r ∈ w i
  have he : (Sum.inl r : ℕ ⊕ ι) ∈ labels w i ↔ r ∈ w i := by
    simp [labels, Finset.mem_image]
  rw [he]
  exact ⟨And.right, fun hr => ⟨hw hr, hr⟩⟩

theorem width (w : ι → Finset ℕ) (i : ι) {D : ℕ} (h : (w i).card ≤ D) :
    (labels w i).card ≤ D + 1 := by
  rw [labels, Finset.card_insert_of_notMem (coin_notMem_prime_image w i),
    Finset.card_image_of_injective _ Sum.inl_injective]
  exact Nat.add_le_add_right h 1

theorem marginal (w : ι → Finset ℕ) (p : ℕ → ℝ) {ρ : ℝ} (i : ι)
    (hρ : 0 < ρ) (h : 2 * ρ ≤ ∏ r ∈ w i, p r) :
    (∏ b ∈ labels w i, prob w p ρ b) = ρ := by
  rw [labels, Finset.prod_insert (coin_notMem_prime_image w i),
    Finset.prod_image Sum.inl_injective.injOn]
  change (ρ / (∏ r ∈ w i, p r)) * (∏ r ∈ w i, p r) = ρ
  exact div_mul_cancel₀ _ (by linarith only [hρ, h])

private theorem coin_bounds (w : ι → Finset ℕ) (p : ℕ → ℝ) {ρ : ℝ} (i : ι)
    (hρ : 0 < ρ) (h : 2 * ρ ≤ ∏ r ∈ w i, p r) :
    0 ≤ prob w p ρ (Sum.inr i) ∧ 2 * prob w p ρ (Sum.inr i) ≤ 1 := by
  have hd : 0 < ∏ r ∈ w i, p r := by linarith only [hρ, h]
  change 0 ≤ ρ / (∏ r ∈ w i, p r) ∧ 2 * (ρ / (∏ r ∈ w i, p r)) ≤ 1
  refine ⟨div_nonneg hρ.le hd.le, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hd, one_mul]
  exact h

theorem prob_bounds (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hp : ∀ r ∈ S, 0 ≤ p r ∧ p r ≤ 1)
    (hcoin : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r) :
    ∀ b ∈ bits S I, 0 ≤ prob w p ρ b ∧ prob w p ρ b ≤ 1 := by
  intro b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    exact hp r hr
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hlo, hug⟩ := coin_bounds w p i hρ (hcoin i hi)
    exact ⟨hlo, by linarith only [hug]⟩

theorem small {S : Finset ℕ} (hS : Primes S) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hp : ∀ r ∈ S, 2 * p r ≤ (r : ℝ) ^ (-89 / 100 : ℝ))
    (hcoin : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r) :
    ∀ b ∈ bits S I, 2 * prob w p ρ b ≤ ((setup hS I).r b : ℝ) ^ (-89 / 100 : ℝ) := by
  intro b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    exact hp r hr
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    change 2 * prob w p ρ (Sum.inr i) ≤ ((1 : ℕ) : ℝ) ^ (-89 / 100 : ℝ)
    simpa only [Nat.cast_one, Real.one_rpow] using (coin_bounds w p i hρ (hcoin i hi)).2

theorem inter (w : ι → Finset ℕ) {i j : ι} (h : i ≠ j) :
    labels w i ∩ labels w j = ((w i ∩ w j).image Sum.inl : Finset (ℕ ⊕ ι)) := by
  ext b
  cases b with
  | inl r => simp [labels, Finset.mem_image]
  | inr k =>
    by_cases hk : i = k
    · subst k
      simp [labels, Finset.mem_image, h.symm]
    · have hk' : k ≠ i := fun he => hk he.symm
      simp [labels, Finset.mem_image, hk']

end BPSW.HitCoins
end

/- Adapted from BPSW.HitCharge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitOverlap BPSW.HitSpread BPSW.HitPool BPSW.HitCoins

namespace BPSW.HitCharge

variable {ι : Type*}

theorem links_sum (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ)
    {D : ℕ} (h : ∀ i ∈ I, (w i).card ≤ D) :
    (∑ r ∈ S, links I w r) ≤ I.card * D := by
  calc
    _ = ∑ r ∈ S, ∑ i ∈ I, if r ∈ w i then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter]
      simp [links,fibre]
      congr 2
    _ = ∑ i ∈ I, ∑ r ∈ S, if r ∈ w i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ I, D := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      exact (Finset.card_le_card (show S.filter (fun r => r ∈ w i) ⊆ w i from
        fun r hr => (Finset.mem_filter.mp hr).2)).trans (h i hi)
    _ = _ := by simp

theorem single (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    {D : ℕ} (h : ∀ i ∈ I, (w i).card ≤ D) {α : ℝ} (ha : 0 < α)
    (hp : ∀ r ∈ S, α * links I w r ≤ p r) :
    (∑ r ∈ S, (links I w r : ℝ)^2 * (1 / p r)) ≤ I.card * (D : ℝ) / α := by
  calc
    _ ≤ ∑ r ∈ S, (links I w r : ℝ) / α := by
      refine Finset.sum_le_sum fun r hr => ?_
      by_cases hz : links I w r = 0
      · simp [hz]
      have hpos : (0:ℝ) < links I w r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have hh := hp r hr
      have ht := (mul_pos ha hpos).trans_le hh
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ ht ha]
      nlinarith only [mul_le_mul_of_nonneg_left hh hpos.le]
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast links_sum S I w h) ha.le

theorem private_coins (w : ι → Finset ℕ) (p : ℕ → ℝ) (ρ : ℝ) {i j : ι} (h : i ≠ j) :
    term (labels w) (prob w p ρ) i j = term w p i j := by
  unfold term
  rw [show (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat from Subsingleton.elim _ _]
  have hi : Function.Injective (Sum.inl : ℕ → ℕ ⊕ ι) := Sum.inl_injective
  have he := inter w h
  convert_to ((labels w i ∩ labels w j).card : ℝ) /
    (∏ r ∈ labels w i ∩ labels w j, prob w p ρ r) = _ using 1
  · congr 6 <;> exact Subsingleton.elim _ _
  rw [he,Finset.card_image_of_injective _ hi,Finset.prod_image hi.injOn]
  rfl

noncomputable def budget (I : Finset ι) (w : ι → Finset ℕ) (D : ℕ) (ρ α η : ℝ) :=
  I.card * ((↑(D+1 : ℕ) : ℝ) * ρ) + ρ^2 * (I.card * (D : ℝ) / α + D * η^2 * overlap I w)

theorem charge (S : Finset ℕ) (I : Finset ι) (w : ι → Finset ℕ) (p : ℕ → ℝ)
    {D : ℕ} (h : ∀ i ∈ I, w i ⊆ S) (hd : ∀ i ∈ I, (w i).card ≤ D)
    {ρ α η : ℝ} (hρ : 0 < ρ) (ha : 0 < α) (he : 0 ≤ η) (he' : η ≤ 1)
    (hp : ∀ r ∈ S, α * links I w r ≤ p r)
    (hl : ∀ i ∈ I, ∀ r ∈ w i, 1 / p r ≤ η * r)
    (hc : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r) :
    spread (bits S I) (labels w) I (prob w p ρ) ≤ budget I w D ρ α η := by
  have hp0 (r) (hr : r ∈ S) : 0 ≤ p r := le_trans (by positivity) (hp r hr)
  have hh := HitPool.bound S I w p h he he' hp0 hl hd
  refine le_trans (spread_le _ I _ _ (fun i hi => subset S I w i hi (h i hi)) hρ
    (fun i hi => marginal w p i hρ (hc i hi)) (D+1) (fun i hi => width w i (hd i hi))) ?_
  unfold budget
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans ?_ (hh.trans (add_le_add (single S I w p hd ha hp) le_rfl))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_)
  exact private_coins w p ρ (Finset.mem_erase.mp hj).1.symm

end BPSW.HitCharge
end

/- Adapted from BPSW.HitRisk in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitMoment BPSW.HitSpread BPSW.MasterBernoulli
open BPSW.MasterAverage BPSW.JointBernoulli

namespace BPSW.HitRisk

variable {ι β : Type*} {M : Finset β} {p : β → ℝ}

theorem restrict (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (base keep : Finset β → Prop)
    (f : Finset β → ℝ) (hf : ∀ a ∈ M.powerset, 0 ≤ f a)
    {t : ℝ} (ht : 0 < t) (h : ∀ a ∈ M.powerset, t > f a → keep a) :
    chance M p base - expectation M p f / t ≤
      chance M p (fun a => base a ∧ keep a) := by
  rw [sub_le_comm, le_div_iff₀ ht]
  unfold chance expectation
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have hw := positive hp a ha
  by_cases hb : base a
  · rw [if_pos hb]
    by_cases hk : keep a
    · rw [if_pos ⟨hb,hk⟩,sub_self,zero_mul]
      exact mul_nonneg hw (hf a ha)
    · rw [if_neg (fun h => hk h.2),sub_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt fun hh => hk (h a ha hh)) hw
  · rw [if_neg hb, if_neg (fun h => hb h.1), sub_zero,zero_mul]
    exact mul_nonneg hw (hf a ha)

noncomputable def risk (M : Finset β) (labels : ι → Finset β) (I : Finset ι)
    (μ : ℝ) (a : Finset β) :=
  (((points I labels a).card : ℝ) - μ)^2 + energy M labels (points I labels a)

theorem expected (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) {μ : ℝ} (hm : (∑ i ∈ I, ∏ r ∈ labels i, p r) = μ) :
    expectation M p (risk M labels I μ) ≤ 2 * spread M labels I p := by
  subst μ
  have he := mean_energy M I labels p h
  have hv := variance M I labels p h
  have hs := second_le M I labels p h (fun i hi => (hp i hi).1)
  unfold expectation at he hv
  unfold expectation risk
  simp_rw [mul_add,Finset.sum_add_distrib]
  linarith only [he,hv,hs]

def good (I : Finset ι) (labels : ι → Finset β) (D : ℕ) (μ e : ℝ) (a : Finset β) : Prop :=
  μ - 2*e ≤ (trim labels (points I labels a) D).card ∧
    ((points I labels a).card : ℝ) ≤ μ + e

theorem sufficient (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) (D : ℕ) {μ e t : ℝ} (he : 0 ≤ e)
    (ht : t ≤ e^2) (hd : t ≤ e * (D + 1 : ℝ)) (a : Finset β)
    (hr : risk M labels I μ a < t) : good I labels D μ e a := by
  let B := points I labels a
  let V := trim labels B D
  have hn : 0 ≤ energy M labels B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : ((B.card : ℝ) - μ)^2 + energy M labels B < t := hr
  have hh : |(B.card : ℝ) - μ| ≤ e := by
    exact (sq_le_sq₀ (abs_nonneg _) he).mp (by rw [sq_abs]; linarith only [hu,ht,hn])
  obtain ⟨hl,hh'⟩ := abs_le.mp hh
  have hu' := removed M labels B D (fun i hi => h i (Finset.mem_filter.mp hi).1)
  have hc : ((B \ V).card : ℝ) ≤ e := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (D:ℝ) + 1)
    exact hu'.trans (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hu.le.trans hd))
  have hs : V ⊆ B := Finset.filter_subset _ _
  have hv : ((B \ V).card : ℝ) + V.card = B.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hs
  change μ - 2*e ≤ V.card ∧ (B.card : ℝ) ≤ μ + e
  constructor <;> linarith only [hl,hh',hv,hc]

theorem mass (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset ι) (labels : ι → Finset β)
    (h : ∀ i ∈ I, labels i ⊆ M) {μ : ℝ} (hm : (∑ i ∈ I, ∏ r ∈ labels i, p r) = μ)
    (D : ℕ) {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t)
    (hs : t ≤ e^2) (hd : t ≤ e * (D + 1 : ℝ)) (base : Finset β → Prop) :
    chance M p base - 2 * spread M labels I p / t ≤
      chance M p (fun a => base a ∧ good I labels D μ e a) := by
  refine le_trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (expected hp I labels h hm) ht.le)) ?_
  refine restrict hp base _ _ ?_ ht (fun a _ => sufficient I labels h D he hs hd a)
  exact fun _ _ => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end BPSW.HitRisk
end

/- Adapted from BPSW.HitDeletion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.TestSpectrum BPSW.WordRange BPSW.WordLabels BPSW.HitMoment BPSW.HitSpread

namespace BPSW.HitDeletion

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ} {l : Labels M}

noncomputable abbrev B (P : Population ι l d) (I : Finset ι) (a : Finset β) : Finset ι :=
  trim P.labels (points I P.labels a) P.D

noncomputable def survivors (P : Population ι l d) (I : Finset ι) (a : Finset β)
    (X : Finset ℕ) : Finset ι :=
  (B P I a).filter fun i => Disjoint X (high l (P.labels i))

theorem sub (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) :
    survivors P I a X ⊆ B P I a :=
  Finset.filter_subset _ _

private theorem mem_points_of_mem_trim (P : Population ι l d) (I : Finset ι) (a : Finset β)
    {i : ι} (hi : i ∈ B P I a) : i ∈ points I P.labels a :=
  (Finset.mem_filter.mp hi).1

theorem loss (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) :
    (B P I a).card ≤ (survivors P I a X).card + (X ∩ high l a).card * P.D := by
  let keep (i : ι) := Disjoint X (high l (P.labels i))
  let hit (r : ℕ) := fibre P.labels (B P I a) (l.tag r)
  have hCover : (B P I a).filter (fun i => ¬keep i) ⊆ (X ∩ high l a).biUnion hit := by
    intro i hi
    obtain ⟨hiB, hNot⟩ := Finset.mem_filter.mp hi
    obtain ⟨r, hrX, hrLabel⟩ := Finset.not_disjoint_iff.mp hNot
    have hiA : P.labels i ⊆ a := (Finset.mem_filter.mp (mem_points_of_mem_trim P I a hiB)).2
    have hrA := high_mono l hiA hrLabel
    exact Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_inter.mpr ⟨hrX, hrA⟩,
        Finset.mem_filter.mpr ⟨hiB, ((mem_high l).mp hrLabel).2⟩⟩
  have hLoss : ((B P I a).filter (fun i => ¬keep i)).card ≤ (X ∩ high l a).card * P.D :=
    (Finset.card_le_card hCover).trans
      (Finset.card_biUnion_le_card_mul (X ∩ high l a) hit P.D
        (fun r _ => HitSpread.degree P.labels (points I P.labels a) P.D (l.tag r)))
  rw [← Finset.card_filter_add_card_filter_not (s := B P I a) keep]
  exact Nat.add_le_add_left hLoss _

theorem degree (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ) (r : β) :
    ((survivors P I a X).filter fun i => r ∈ P.labels i).card ≤ P.D :=
  (Finset.card_le_card (Finset.filter_subset_filter _ (sub P I a X))).trans
    (HitSpread.degree P.labels (points I P.labels a) P.D r)

theorem induced (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : P.labels i ⊆ a :=
  (Finset.mem_filter.mp (mem_points_of_mem_trim P I a (sub P I a X hi))).2

theorem kept (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : high l (P.labels i) ⊆ high l a \ X := by
  intro r hr
  have hd : Disjoint X (high l (P.labels i)) := (Finset.mem_filter.mp hi).2
  exact Finset.mem_sdiff.mpr
    ⟨high_mono l (induced P I a X i hi) hr, fun hrX => Finset.disjoint_left.mp hd hrX hr⟩

theorem original (P : Population ι l d) (I : Finset ι) (a : Finset β) (X : Finset ℕ)
    (i : ι) (hi : i ∈ survivors P I a X) : i ∈ I :=
  (Finset.mem_filter.mp (mem_points_of_mem_trim P I a (sub P I a X hi))).1

end BPSW.HitDeletion
end

/- Adapted from BPSW.HitCut in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.TestSpectrum BPSW.WordRange BPSW.WordLabels BPSW.MasterCrt
open BPSW.HitMoment BPSW.HitSpread BPSW.HitDeletion

namespace BPSW.HitCut

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

theorem representatives (T : Finset ℕ) (ht : T ⊆ l.S) :
    ∃ y : ℕ → (ZMod (modulus T))ˣ, ∀ i, (y (P.b i) : ZMod (modulus T)) = P.b i := by
  have hc (i) : ∃ v : (ZMod (modulus T))ˣ, (v : ZMod (modulus T)) = P.b i :=
    PrimitivePower.unit_of_coordinates (P.b i) (fun p => P.u p i)
      (fun p hp => P.unit p (ht hp) i)
  choose v hv using hc
  let y (n : ℕ) := if hn : ∃ i, P.b i = n then v hn.choose else 1
  refine ⟨y,fun i => ?_⟩
  have he : ∃ j, P.b j = P.b i := ⟨i,rfl⟩
  change ((if hn : ∃ j, P.b j = P.b i then v hn.choose else 1) : (ZMod (modulus T))ˣ).val = _
  rw [dif_pos he,hv,he.choose_spec]

theorem size (I : Finset ι) (a : Finset β) (X : Finset ℕ) {μ e : ℝ} {k : ℕ}
    (hg : HitRisk.good I P.labels P.D μ e a) (hx : (X ∩ high l a).card ≤ k) :
    μ - 2*e - k * (P.D : ℝ) ≤ (survivors P I a X).card ∧
      ((survivors P I a X).card : ℝ) ≤ μ + e := by
  have hs := (loss P I a X).trans (Nat.add_le_add_left (Nat.mul_le_mul_right P.D hx) _)
  have he : ((trim P.labels (points I P.labels a) P.D).card : ℝ) ≤
      (survivors P I a X).card + k * (P.D : ℝ) := by exact_mod_cast hs
  have hu : survivors P I a X ⊆ points I P.labels a :=
    (HitDeletion.sub P I a X).trans (Finset.filter_subset _ _)
  exact ⟨sub_le_iff_le_add.mpr (hg.1.trans he),
    (Nat.cast_le.mpr (Finset.card_le_card hu)).trans hg.2⟩

theorem exists_cut (I F : Finset ι) (a : Finset β) (X : Finset ℕ) {μ e ζ : ℝ} {k : ℕ}
    (hm : ∀ i ∈ I, (∏ r ∈ P.labels i, P.p r) = P.ρ)
    (hg : HitRisk.good I P.labels P.D μ e a) (hx : (X ∩ high l a).card ≤ k)
    (hz : 0 ≤ ζ)
    (hs : P.R + (↑(P.s+1 : ℕ) : ℝ) * (1 + P.width * (P.D : ℝ)) + (P.m : ℝ) * P.D +
      1600 * (P.qmax : ℝ) ^ 2 * ((μ + e + F.card) * ζ) ≤ μ - 2*e - k * (P.D : ℝ)) :
    ∃ c : Cut P a, c.T = high l a \ X ∧ c.B = survivors P I a X ∧
      c.C = c.B ∪ F ∧ c.δ = c.C.card * ζ := by
  let T := high l a \ X
  let C := survivors P I a X ∪ F
  have ht : T ⊆ high l a := Finset.sdiff_subset
  have hu := ht.trans (high_subset l a)
  obtain ⟨y,hy⟩ := representatives P T hu
  obtain ⟨hlo,hhi⟩ := size P I a X hg hx
  have hC : (C.card : ℝ) ≤ μ + e + F.card := by
    refine le_trans ?_ (add_le_add hhi le_rfl)
    exact_mod_cast Finset.card_union_le (survivors P I a X) F
  refine ⟨{
    T := T
    subT := ht
    hT := fun p hp => l.prime p (hu hp)
    y := y
    B := survivors P I a X
    C := C
    sub := Finset.subset_union_left
    hy := fun i _ => hy i
    induced := induced P I a X
    marginal := fun i hi => hm i (original P I a X i hi)
    degree := HitDeletion.degree P I a X
    δ := C.card * ζ
    positive := mul_nonneg (Nat.cast_nonneg _) hz
    room := ?_ },rfl,rfl,rfl,rfl⟩
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hC hz) (by positivity))) (hs.trans hlo)

end BPSW.HitCut
end

/- Adapted from BPSW.HitBase in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.HitMoment BPSW.HitSpread BPSW.MasterBernoulli
open BPSW.MasterAverage BPSW.JointBernoulli
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum

namespace BPSW.HitBase

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

def event (I : Finset ι) (e : ℝ) (other : Finset ℕ → Prop) (a : Finset β) :=
  (other (high l a) ∧ (high l a).card ≤ P.k) ∧
    HitRisk.good I P.labels P.D (I.card * P.ρ) e a

theorem first {α : Type*} (S : Finset α) (p : α → ℝ) :
    expectation S p (fun s => (s.card : ℝ)) = ∑ i ∈ S, p i := by
  have hh := MasterThinning.sum_card_inter_eq S S p
  rw [Finset.inter_self] at hh
  refine Eq.trans ?_ hh
  exact Finset.sum_congr rfl fun s hs => by rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hs)]

theorem size (other : Finset ℕ → Prop) :
    chance l.S (fun i => P.p (l.tag i)) other -
      (∑ i ∈ l.S, P.p (l.tag i)) / (P.k + 1 : ℝ) ≤
      chance M P.p (fun a => other (high l a) ∧ (high l a).card ≤ P.k) := by
  let p := fun i => P.p (l.tag i)
  have he : expectation l.S p (fun s => (s.card : ℝ)) = ∑ i ∈ l.S, p i := first l.S p
  rw [WordProject.chance_high l P.p (fun s => other s ∧ s.card ≤ P.k)]
  change chance l.S p other - (∑ i ∈ l.S, p i) / (P.k + 1 : ℝ) ≤ _
  rw [← he]
  refine HitRisk.restrict (fun i hi => P.prob _ (l.mem i hi)) other
    (fun s => s.card ≤ P.k) _ (fun _ _ => Nat.cast_nonneg _) (by positivity) ?_
  intro s _ h
  have hh : s.card < P.k + 1 := by exact_mod_cast h
  exact Nat.le_of_lt_succ hh

theorem mass (I : Finset ι) (other : Finset ℕ → Prop)
    (h : ∀ i ∈ I, P.labels i ⊆ M)
    (hm : ∀ i ∈ I, (∏ r ∈ P.labels i, P.p r) = P.ρ)
    {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t)
    (hs : t ≤ e^2) (hd : t ≤ e * (P.D + 1 : ℝ)) :
    chance l.S (fun i => P.p (l.tag i)) other -
      (∑ i ∈ l.S, P.p (l.tag i)) / (P.k + 1 : ℝ) -
      2 * spread M P.labels I P.p / t ≤ chance M P.p (event P I e other) := by
  have hh : (∑ i ∈ I, ∏ r ∈ P.labels i, P.p r) = I.card * P.ρ := by
    rw [Finset.sum_congr rfl hm,Finset.sum_const,nsmul_eq_mul]
  exact (sub_le_sub (size P other) le_rfl).trans
    (HitRisk.mass P.prob I P.labels h hh P.D he ht hs hd _)

end BPSW.HitBase
end

/- Adapted from BPSW.HitDesign in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.TestSpectrum Real BPSW.MasterCrt BPSW.HitCoins BPSW.HitPool BPSW.HitCharge
open BPSW.WordRange BPSW.MasterAverage BPSW.WordLabels

namespace BPSW.HitDesign

set_option maxHeartbeats 480000 in
structure Pool (ι : Type*) [Fintype ι] (d : ℕ) where
  b : ι → ℕ
  inj : Function.Injective b
  prime : ∀ i, (b i).Prime
  v : ℕ → (ZMod d)ˣ
  S : Finset ℕ
  highPrime : Primes S
  disj : ∀ r ∈ S, ∀ i, r ≠ b i
  I : Finset ι
  w : ι → Finset ℕ
  sub : ∀ i ∈ I, w i ⊆ S
  D : ℕ
  width : ∀ i, (w i).card ≤ D
  p : ℕ → ℝ
  prob : ∀ r ∈ S, 0 ≤ p r ∧ p r ≤ 1
  small : ∀ r ∈ S, 2 * p r ≤ (r : ℝ) ^ (-89 / 100 : ℝ)
  X : ℕ
  z : ℕ
  hz : 0 < z
  hX : 1 < X
  hx : ∀ i, b i ≤ X
  hs : ∀ r ∈ S, z ≤ r ∧ r ≤ X
  pop : 93 * log X ≤ 100 * log (Fintype.card ι)
  ρ : ℝ
  R : ℝ
  η : ℝ
  hR : 0 < R
  hρ : 0 < ρ
  rate : ρ * Fintype.card ι ≤ 8 * R
  hη : 0 ≤ η
  hi : ∀ r ∈ S, p r ≤ η
  feasible : ∀ i ∈ I, 2 * ρ ≤ ∏ r ∈ w i, p r
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ

variable {ι : Type*} [Fintype ι] {d : ℕ} (G : Pool ι d)

set_option maxHeartbeats 480000 in
private theorem tag_bound {β : Type*} {M : Finset β} (l : Labels M)
    (p : β → ℝ) (η : ℝ) (h : ∀ r ∈ l.S, p (l.tag r) ≤ η) :
    ∀ i ∈ l.S.image l.tag, p i ≤ η := by
  intro i hi
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
  exact h r hr

set_option maxHeartbeats 480000 in
noncomputable def population : Population ι (setup G.highPrime G.I) d where
  b := G.b
  inj := G.inj
  prime := G.prime
  v := G.v
  u r i := if h : r ∈ G.S then ZMod.unitOfCoprime (G.b i)
    ((Nat.coprime_primes (G.prime i) (G.highPrime r h)).mpr (G.disj r h i).symm) else 1
  unit := by
    intro r hr i
    change r ∈ G.S at hr
    simp only [dif_pos hr,ZMod.coe_unitOfCoprime]
  labels := labels G.w
  p := prob G.w G.p G.ρ
  prob := prob_bounds G.S G.I G.w G.p G.hρ G.prob G.feasible
  small := small G.highPrime G.I G.w G.p G.hρ G.small G.feasible
  X := G.X
  w := G.z
  hw := G.hz
  hX := G.hX
  hx := G.hx
  hs := G.hs
  pop := G.pop
  ρ := G.ρ
  R := G.R
  η := G.η
  hR := G.hR
  hρ := G.hρ.le
  rate := G.rate
  hη := G.hη
  hi := tag_bound (setup G.highPrime G.I) (prob G.w G.p G.ρ) G.η G.hi
  k := G.K
  D := G.degree
  width := G.D + 1
  hwid := fun i => width G.w i (G.width i)
  s := G.s
  m := G.m
  qmax := G.qmax

set_option maxHeartbeats 480000 in
theorem marg (i : ι) (hi : i ∈ G.I) :
    (∏ r ∈ (population G).labels i, (population G).p r) = (population G).ρ :=
  marginal G.w G.p i G.hρ (G.feasible i hi)

set_option maxHeartbeats 480000 in
theorem lower (other : Finset ℕ → Prop) {α η e t : ℝ} (ha : 0 < α) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hp : ∀ r ∈ G.S, α * links G.I G.w r ≤ G.p r)
    (hl : ∀ i ∈ G.I, ∀ r ∈ G.w i, 1 / G.p r ≤ η * r)
    (he : 0 ≤ e) (ht : 0 < t) (hs : t ≤ e^2) (hd : t ≤ e * (G.degree + 1 : ℝ)) :
    chance G.S G.p other - (∑ i ∈ G.S, G.p i) / (G.K + 1 : ℝ) -
      2 * budget G.I G.w G.D G.ρ α η / t ≤
      chance (bits G.S G.I) (population G).p (HitBase.event (population G) G.I e other) := by
  have hh := HitCharge.charge G.S G.I G.w G.p G.sub (fun i _ => G.width i)
    G.hρ ha hη hη' hp hl G.feasible
  refine le_trans ?_ (HitBase.mass (population G) G.I other
    (fun i hi => HitCoins.subset G.S G.I G.w i hi (G.sub i hi)) (marg G) he ht hs hd)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) ht.le)

end BPSW.HitDesign
end

/- Adapted from BPSW.HitPaid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitCoins BPSW.HitDeletion
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum
open BPSW.NegFifteenFullNeighbours BPSW.NegFifteenProduct

namespace BPSW.HitPaid

variable {ι β : Type*} [Fintype ι] {d : ℕ}

set_option maxHeartbeats 500000 in
theorem extend {p target d : ℕ} {S T : Finset ℕ}
    (h : OldConditions p target d (modulus S)) (hs : S ⊆ T) :
    OldConditions p target d (modulus T) := by
  obtain ⟨m,r,he,hm,hr,hc,ht⟩ := h.succ_split
  exact ⟨h.pred_dvd,h.pred_mod,m,r,he,hm,hr.trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hs),hc,ht⟩

set_option maxHeartbeats 500000 in
structure Paid (G : Pool ι d) where
  F : Finset ι
  nonempty : F.Nonempty
  target : ℕ
  hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : ∀ M : ℕ, M ∣ d → Nat.Coprime 5 M → target ^ 2 ≡ 1 [MOD M]
  rep : ∀ i, (G.v (G.b i) : ZMod d) = G.b i
  sign : ∀ i, 13 < G.b i ∧ Residues (G.b i)
  paid : ∀ i ∈ F, OldConditions (G.b i) target d (modulus ∅)
  rest : ∀ i ∈ G.I, OldConditions (G.b i) target d (modulus (G.w i))

variable {G : Pool ι d} (D : Paid G)

set_option maxHeartbeats 500000 in
theorem valid (a : Finset (ℕ ⊕ ι)) (X : Finset ℕ) (i : ι)
    (hi : i ∈ survivors (population G) G.I a X ∪ D.F) :
    OldConditions (G.b i) D.target d (modulus (high (setup G.highPrime G.I) a \ X)) := by
  rcases Finset.mem_union.mp hi with h | h
  · have hh := HitDeletion.original (population G) G.I a X i h
    apply extend (D.rest i hh)
    have he := high_eq G.highPrime G.I G.w i (G.sub i hh)
    exact he ▸ (show high (setup G.highPrime G.I) (labels G.w i) ⊆
      high (setup G.highPrime G.I) a \ X from kept (population G) G.I a X i h)
  · exact extend (D.paid i h) (Finset.empty_subset _)

variable {M : Finset β} {l : Labels M} {P : Population ι l d} {a : Finset β}

set_option maxHeartbeats 500000 in
structure Retained (c : Cut P a) (F X : Finset ℕ) (target : ℕ) (cap ζ : ℝ) : Prop where
  avoid : Disjoint X c.T
  small : c.T.card ≤ P.k
  sub : F ⊆ c.C.image P.b
  old : ∀ i ∈ c.C.image P.b, OldConditions i target d (modulus c.T)
  bound : ((c.C.image P.b).card : ℝ) ≤ cap
  error : c.δ = ((c.C.image P.b).card : ℝ) * ζ

set_option maxHeartbeats 500000 in
noncomputable def cap (e : ℝ) := G.I.card * G.ρ + e + D.F.card

set_option maxHeartbeats 500000 in
def Room (e ζ : ℝ) (k : ℕ) : Prop :=
  G.R + (↑(G.s+1 : ℕ) : ℝ) * (1 + (↑(G.D+1 : ℕ) : ℝ) * G.degree) +
    (G.m : ℝ) * G.degree + 1600 * (G.qmax : ℝ)^2 * (cap D e * ζ) ≤
      G.I.card * G.ρ - 2*e - k * (G.degree : ℝ)

set_option maxHeartbeats 500000 in
theorem retain {a : Finset (ℕ ⊕ ι)} {X : Finset ℕ} {other : Finset ℕ → Prop}
    {e ζ : ℝ} {k : ℕ} (h : HitBase.event (population G) G.I e other a)
    (hx : (X ∩ high (setup G.highPrime G.I) a).card ≤ k)
    (hz : 0 ≤ ζ) (hs : Room D e ζ k) :
    ∃ c : Cut (population G) a, Retained c (D.F.image G.b) X D.target (cap D e) ζ := by
  obtain ⟨c,ht,hb,hc,hδ⟩ := HitCut.exists_cut (population G) G.I D.F a X
    (marg G) h.2 hx hz hs
  have hn : (c.C.image (population G).b).card = c.C.card :=
    Finset.card_image_of_injective _ G.inj
  refine ⟨c,?_,(Finset.card_le_card c.subT).trans h.1.2,?_,?_,?_,?_⟩
  · rw [ht]
    exact Finset.disjoint_left.mpr fun _ hy hu => (Finset.mem_sdiff.mp hu).2 hy
  · rw [hc]
    exact Finset.image_mono G.b Finset.subset_union_right
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [ht]
    rw [hc,hb] at hi
    exact valid D a X i hi
  · rw [hn,hc,hb]
    have hu := (HitCut.size (population G) G.I a X h.2 hx).2
    refine le_trans ?_ (add_le_add hu (le_refl (D.F.card : ℝ)))
    exact_mod_cast Finset.card_union_le (survivors (population G) G.I a X) D.F
  · rw [hn,hδ]

end BPSW.HitPaid
end

/- Adapted from BPSW.HitUniform in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitPaid BPSW.HitSieve BPSW.HitCoins
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum BPSW.MixSuccess BPSW.CutSample

namespace BPSW.HitUniform

variable {ι β : Type*} [Fintype ι] {d : ℕ} {M : Finset β} {l : Labels M}
    {P : Population ι l d} {a : Finset β}

set_option maxHeartbeats 600000 in
theorem size (c : Cut P a) (h : c.T.card ≤ P.k) : modulus c.T ≤ P.X ^ P.k := by
  calc
    _ ≤ ∏ _i ∈ c.T, P.X := Finset.prod_le_prod' fun i hi =>
      (P.hs i (high_subset l a (c.subT hi))).2
    _ = _ ^ c.T.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (zero_lt_one.trans P.hX) h

variable {G : Pool ι d} (D : Paid G)
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {T X : Finset ℕ} {m J L H k t : ℕ} {e quota u : ℝ}

set_option maxHeartbeats 600000 in
def full (G : Pool ι d) := Finset.univ.image G.b

set_option maxHeartbeats 600000 in
structure Scale (D : Paid G) (r : ∀ b, ℕ → (ZMod (R b))ˣ)
    (T : Finset ℕ) (m J L H k t : ℕ) (e quota u : ℝ) where
  E : ℕ
  A : ℕ
  N : ℕ
  Y : ℕ
  width : ℕ
  n : ℕ
  z : ℕ
  p : ℝ
  ζ : ℝ
  ε : ℝ
  hz : 0 ≤ ζ
  hm : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ E
  hA : E ∣ A
  paid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ A
  hN : G.X ^ G.K ≤ 2 ^ N
  hn : n ≤ T.card
  quota_le : quota ≤ n
  hs : ε ≤ (D.F.card : ℝ)
  he : 0 ≤ e
  scaleF : (D.F.card : ℝ) * (cap D u * ζ) ≤ e^2
  hδ : ε ≤ (D.F.card : ℝ) * ζ
  power : (J : ℝ)^2 * ε ≤ D.F.card * ζ
  scale : (N : ℝ)^2 * ((E : ℝ)^2 * ε) ≤ D.F.card * ζ
  ht : 0 < t
  hH : t ^ G.K * G.X ^ (k - 1) ≤ H
  hY : 0 < Y
  bounds : Bounds d (G.X ^ G.K) Y width E A (cap D u) p ε
  rough : ∀ b ∈ T, Squarefree (R b) ∧ (R b).primeFactors.card ≤ width ∧ R b ≤ Y
  lift : ∀ b ∈ T, ∀ i ∈ full G, (r b i : ZMod (R b)) = i

variable [NeZero d] {D} (s : Scale D r T m J L H k t e quota u)

set_option maxHeartbeats 600000 in
def Prepared (S : Finset ℕ) (hS : Primes S) : Prop :=
  2 ^ (Monoid.exponent (ZMod (modulus S))ˣ).factorization 2 ∣ s.A ∧
  Lists (full G) T G.v R D.target s.E s.A L (s.n+s.z) S hS

set_option maxHeartbeats 600000 in
theorem old {a : Finset (ℕ ⊕ ι)} (U : Input (population G) r T m J)
    (c : Cut (population G) a)
    (hr : Retained c (D.F.image G.b) X D.target (cap D u) s.ζ)
    (hp : Prepared s c.T c.hT) (hl : loss U L H c ≤ s.z) :
    Nonempty (Old U (D.F.image G.b) X c L H k t e quota) := by
  letI : NeZero (modulus c.T) := nonzero c
  have hf : (D.F.image G.b).card = D.F.card := Finset.card_image_of_injective _ G.inj
  have hc : D.F.card ≤ (c.C.image (population G).b).card := hf ▸ Finset.card_le_card hr.sub
  have hd : (D.F.card : ℝ) * s.ζ ≤ c.δ := by
    rw [hr.error]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) s.hz
  have hsub : c.C.image (population G).b ⊆ full G :=
    Finset.image_mono G.b (Finset.subset_univ _)
  have hq := HitSieve.union_prob s.bounds
  refine ⟨{
    avoid := hr.avoid
    small := hr.small
    sub := hr.sub
    target := D.target
    paidRep := ?_
    primes := ?_
    old := hr.old
    hd := D.hd
    ht := D.ht
    ht2 := D.ht2
    p := s.p
    hp := s.bounds.hp.le
    hp1 := s.bounds.hp1
    A := s.A
    q := 1 - (1-s.p)^s.A
    eq := rfl
    hq := hq.1
    hq1 := hq.2
    E := s.E
    hm := s.hm
    hL := s.hA
    paid := s.paid
    label := hp.1
    ε := s.ε
    hε := s.bounds.he
    hδ := s.hδ.trans hd
    power := s.power.trans hd
    N := s.N
    n := s.n
    z := s.z
    hN := s.hN
    scale := s.scale.trans hd
    hn := s.hn
    quota_le := s.quota_le
    loss_le := hl
    sieve := HitSieve.supply c.hT c.y s.bounds (size c hr.small) hsub hr.bound
      (s.hs.trans (Nat.cast_le.mpr hc)) ((Finset.card_pos.mpr D.nonempty).trans_le hc)
      s.hY s.rough s.lift hp.2
    he := s.he
    scaleF := ?_
    htpos := s.ht
    hH := s.hH }⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact D.rep i
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨G.prime i,D.sign i⟩
  · rw [hf,hr.error]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr.bound s.hz) (Nat.cast_nonneg _)) s.scaleF

end BPSW.HitUniform
end

/- Adapted from BPSW.PairTorsion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairTorsion

def pairs (Q : Finset ℕ) : ℕ :=
  ∏ r ∈ Q, ∏ s ∈ Q.erase r, Nat.gcd (r - 1) (s - 1)

private theorem layer_le (b n : ℕ) : (2 * b) * n ≤ n * (n - 1) + b * (b + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hConsecutive (x : ℤ) : 0 ≤ x * (x - 1) := by
    by_cases h : x ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  zify [hn1]
  nlinarith only [hConsecutive ((n : ℤ) - b)]

private theorem min_succ (x a : ℕ) :
    min x (a + 1) = min x a + (if a < x then 1 else 0) := by
  by_cases h : a < x
  · rw [if_pos h, min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h)]
  · have hh : x ≤ a := le_of_not_gt h
    rw [if_neg h, min_eq_left hh, min_eq_left (hh.trans (Nat.le_succ a)), add_zero]

private theorem layer_pairs (Q : Finset ℕ) (v : ℕ → ℕ) (a : ℕ) :
    (∑ r ∈ Q, ∑ s ∈ Q.erase r, if a < min (v r) (v s) then 1 else 0) =
      (Q.filter fun r => a < v r).card * ((Q.filter fun r => a < v r).card - 1) := by
  let R := Q.filter fun r => a < v r
  calc
    _ = ∑ r ∈ Q, if a < v r then (R.erase r).card else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : a < v r
      · have hFilter : (Q.erase r).filter (fun s => a < v s) = R.erase r := by
          ext s
          simp only [R, Finset.mem_filter, Finset.mem_erase]
          tauto
        simp only [lt_min_iff, hr, true_and, ← Finset.sum_filter, hFilter]
        simp
      · simp [hr]
    _ = _ := by
      rw [← Finset.sum_filter]
      change (∑ r ∈ R, (R.erase r).card) = R.card * (R.card - 1)
      calc
        _ = ∑ _r ∈ R, (R.card - 1) := Finset.sum_congr rfl fun _ hr =>
          Finset.card_erase_of_mem hr
        _ = _ := by simp

private theorem clipped (Q : Finset ℕ) (v : ℕ → ℕ) (b a : ℕ) :
    (2 * b) * (∑ r ∈ Q, min (v r) a) ≤
      (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) a) + (b * (b + 1)) * a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hLeft :
        (∑ r ∈ Q, min (v r) (a + 1)) =
          (∑ r ∈ Q, min (v r) a) + (Q.filter fun r => a < v r).card := by
      simp only [min_succ, Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    have hRight :
        (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) (a + 1)) =
          (∑ r ∈ Q, ∑ s ∈ Q.erase r, min (min (v r) (v s)) a) +
            (Q.filter fun r => a < v r).card * ((Q.filter fun r => a < v r).card - 1) := by
      simp only [min_succ, Finset.sum_add_distrib]
      rw [layer_pairs]
    rw [hLeft, hRight, Nat.mul_add, Nat.mul_succ]
    have hLayer := layer_le b (Q.filter fun r => a < v r).card
    omega

theorem divides (Q : Finset ℕ) (hQ : ∀ r ∈ Q, 1 < r) (j b : ℕ) (hj : 0 < j) :
    (∏ r ∈ Q, Nat.gcd (r - 1) j) ^ (2 * b) ∣ pairs Q * j ^ (b * (b + 1)) := by
  have hSub (r : ℕ) (hr : r ∈ Q) : 0 < r - 1 := Nat.sub_pos_of_lt (hQ r hr)
  have hGcd (r : ℕ) (hr : r ∈ Q) : Nat.gcd (r - 1) j ≠ 0 :=
    (Nat.gcd_pos_of_pos_left j (hSub r hr)).ne'
  have hPair (r : ℕ) (hr : r ∈ Q) (s : ℕ) (_hs : s ∈ Q.erase r) :
      Nat.gcd (r - 1) (s - 1) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left (s - 1) (hSub r hr)).ne'
  have hInner (r : ℕ) (hr : r ∈ Q) : (∏ s ∈ Q.erase r, Nat.gcd (r - 1) (s - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (hPair r hr)
  have hPairs : pairs Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hInner
  have hProd : (∏ r ∈ Q, Nat.gcd (r - 1) j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hGcd
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hProd)
    (mul_ne_zero hPairs (pow_ne_zero _ hj.ne'))).mp
  intro p
  let v (r : ℕ) := (r - 1).factorization p
  have hG :
      (∏ r ∈ Q, Nat.gcd (r - 1) j).factorization p =
        ∑ r ∈ Q, min (v r) (j.factorization p) := by
    rw [Nat.factorization_prod_apply hGcd]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.factorization_gcd (hSub r hr).ne' hj.ne', Finsupp.inf_apply]
  have hP : (pairs Q).factorization p = ∑ r ∈ Q, ∑ s ∈ Q.erase r, min (v r) (v s) := by
    unfold pairs
    rw [Nat.factorization_prod_apply hInner]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Nat.factorization_prod_apply (hPair r hr)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Nat.factorization_gcd (hSub r hr).ne' (hSub s (Finset.mem_of_mem_erase hs)).ne',
      Finsupp.inf_apply]
  simp only [Nat.factorization_mul hPairs (pow_ne_zero _ hj.ne'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, Nat.nsmul_eq_mul, hG, hP]
  refine (clipped Q v b (j.factorization p)).trans (Nat.add_le_add_right ?_ _)
  exact Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum fun s _ => min_le_left (min (v r) (v s)) _

end BPSW.PairTorsion
end

/- Adapted from BPSW.HitTorsion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum BPSW.MixSuccess

namespace BPSW.HitTorsion

variable {ι β : Type*} [Fintype ι] {d : ℕ} {M : Finset β} {l : Labels M}
    {P : Population ι l d} {a : Finset β}
    {V b j W : ℕ}

set_option maxHeartbeats 480000 in
theorem bound {S Q : Finset ℕ} (hS : Primes S) (h : Q ⊆ S)
    (hv : PairTorsion.pairs S ≤ V) (hb : 0 < b) (hj : 0 < j)
    (hw : V * j^(b*(b+1)) ≤ W^(2*b)) :
    (∏ r ∈ Q, Nat.gcd (r-1) j) ≤ W := by
  have hp (r : ℕ) (hr : r ∈ S) : 1 < r := (hS r hr).one_lt
  have hh : 0 < PairTorsion.pairs S := Finset.prod_pos fun r hr =>
    Finset.prod_pos fun s _ => Nat.gcd_pos_of_pos_left (s-1) (Nat.sub_pos_of_lt (hp r hr))
  have hd := PairTorsion.divides S hp j b hj
  have hc := Nat.le_of_dvd (mul_pos hh (pow_pos hj _)) hd
  refine (Nat.pow_le_pow_iff_left (by omega : 2*b ≠ 0)).mp ?_
  have hd' := Finset.prod_dvd_prod_of_subset Q S (fun r => Nat.gcd (r-1) j) h
  have hu := Nat.le_of_dvd (Finset.prod_pos fun r _ => Nat.gcd_pos_of_pos_right (r-1) hj) hd'
  exact (Nat.pow_le_pow_left hu _).trans (hc.trans ((Nat.mul_le_mul_right _ hv).trans hw))

set_option maxHeartbeats 480000 in
structure Control (V : ℕ) where
  b : ℕ
  pos : 0 < b
  cap : ℕ → ℕ
  h : ∀ j, 0 < j → V * j^(b*(b+1)) ≤ (cap j)^(2*b)

variable (C : Control V)

set_option maxHeartbeats 480000 in
def room (A : Band P) : Prop :=
  ∀ j, 0 < j → j < A.q →
    A.L ^ ((P.s+1)*P.width) * P.X ^ A.h * C.cap j * P.X ^ A.e ≤ A.lo

set_option maxHeartbeats 480000 in
theorem fits_of (A : Band P) (hs : (high l a).card ≤ P.k)
    (hv : PairTorsion.pairs (high l a) ≤ V) (hr : room C A) : fits A a := by
  refine ⟨hs, fun j hj hj' => le_trans ?_ (hr j hj hj')⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (bound (fun p hp => l.prime p (high_subset l a hp)) Finset.Subset.rfl hv C.pos hj (C.h j hj)))

set_option maxHeartbeats 480000 in
def amount (d k L H J j : ℕ) :=
  d * (if j < J then min (H^3 * 2^k) (L^3 * 2^k * C.cap j) else H^3 * 2^k)

set_option maxHeartbeats 480000 in
theorem size_le [NeZero d] (c : Cut P a) (L H J : ℕ)
    (hs : (high l a).card ≤ P.k) (hv : PairTorsion.pairs (high l a) ≤ V) (hj : 0 < j) :
    MixTest.size c L H J j ≤ amount C d P.k L H J j := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) ((Finset.card_le_card c.subT).trans hs)
  unfold MixTest.size amount
  refine Nat.mul_le_mul (MasterDraw.char_bound d) ?_
  split
  · exact min_le_min (Nat.mul_le_mul_left _ ht)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht)
        (bound (fun p hp => l.prime p (high_subset l a hp)) c.subT hv C.pos hj (C.h j hj)))
  · exact Nat.mul_le_mul_left _ ht

variable {T : Finset ℕ} {R : ℕ → ℕ}
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J : ℕ}

set_option maxHeartbeats 480000 in
noncomputable def price (U : Input P r T m J) (L H : ℕ) :=
  ∑ j ∈ Finset.Ioc m J, (amount C d P.k L H J j : ℝ) * Real.sqrt (U.D.card + U.t j)

set_option maxHeartbeats 480000 in
theorem loss_le [NeZero d] (U : Input P r T m J) (c : Cut P a) (L H : ℕ)
    (hs : (high l a).card ≤ P.k) (hv : PairTorsion.pairs (high l a) ≤ V) :
    loss U L H c ≤ price C U L H := by
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (size_le C c L H J hs hv ?_)) (Real.sqrt_nonneg _)
  exact (Nat.zero_le m).trans_lt (Finset.mem_Ioc.mp hj).1

end BPSW.HitTorsion
end

/- Adapted from BPSW.PairMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterAverage BPSW.MasterBernoulli BPSW.JointBernoulli

namespace BPSW.PairMoment

noncomputable def cost (S : Finset ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ r ∈ S, ∑ s ∈ S.erase r,
    p r * p s * Real.log (Nat.gcd (r - 1) (s - 1) : ℕ)

private theorem pairs_pos (a : Finset ℕ) (ha : ∀ r ∈ a, 1 < r) :
    0 < PairTorsion.pairs a :=
  Finset.prod_pos fun r hr => Finset.prod_pos fun s _ =>
    Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))

private theorem log_pairs_eq (a : Finset ℕ) (ha : ∀ r ∈ a, 1 < r) :
    Real.log (PairTorsion.pairs a) =
      ∑ r ∈ a, ∑ s ∈ a.erase r, Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) := by
  unfold PairTorsion.pairs
  simp only [Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro r hr
    exact Real.log_prod fun s _ => by
      exact_mod_cast (Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))).ne'
  · intro r hr
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    exact_mod_cast (Nat.gcd_pos_of_pos_left (s - 1) (Nat.sub_pos_of_lt (ha r hr))).ne'

private theorem log_pairs_eq_indicators (S a : Finset ℕ) (ha : a ⊆ S)
    (hS : ∀ r ∈ S, 1 < r) :
    Real.log (PairTorsion.pairs a) = ∑ r ∈ S, ∑ s ∈ S.erase r,
      if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0 := by
  have hFilter : S.filter (fun r => r ∈ a) = a := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨ha hr, hr⟩⟩
  have hErase (r : ℕ) : (S.erase r).filter (fun s => s ∈ a) = a.erase r := by
    rw [Finset.filter_erase, hFilter]
  have hIndicator (r : ℕ) :
      (∑ s ∈ S.erase r, if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) =
        if r ∈ a then ∑ s ∈ a.erase r, Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0 := by
    by_cases hr : r ∈ a
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hr, true_and,
        if_true, ← Finset.sum_filter, hErase]
    · simp [Finset.insert_subset_iff, hr]
  simp_rw [hIndicator]
  rw [← Finset.sum_filter, hFilter, log_pairs_eq a (fun r hr => hS r (ha hr))]

theorem expected (S : Finset ℕ) (p : ℕ → ℝ) (hS : ∀ r ∈ S, 1 < r) :
    expectation S p (fun a => Real.log (PairTorsion.pairs a)) = cost S p := by
  unfold expectation cost
  calc
    _ = ∑ a ∈ S.powerset, bernoulliWeight S p a * (∑ r ∈ S, ∑ s ∈ S.erase r,
        if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) := by
      exact Finset.sum_congr rfl fun a ha => by
        simp only [log_pairs_eq_indicators S a (Finset.mem_powerset.mp ha) hS]
    _ = ∑ r ∈ S, ∑ s ∈ S.erase r, ∑ a ∈ S.powerset, bernoulliWeight S p a *
        (if {r, s} ⊆ a then Real.log (Nat.gcd (r - 1) (s - 1) : ℕ) else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := S.powerset) (t := S)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      have hSub : {r, s} ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hs)⟩
      have hWeight := MasterThinning.sum_containing_eq_prod S {r, s} p hSub
      rw [Finset.prod_insert (Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hs).symm),
        Finset.prod_singleton] at hWeight
      simpa only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero] using
        congrArg (fun w : ℝ => w * Real.log (Nat.gcd (r - 1) (s - 1) : ℕ)) hWeight

theorem restrict (S : Finset ℕ) (p : ℕ → ℝ) (base : Finset ℕ → Prop)
    (hS : ∀ r ∈ S, 1 < r) (hp : ∀ r ∈ S, 0 ≤ p r ∧ p r ≤ 1) (V : ℕ) (hV : 1 < V) :
    chance S p base - cost S p / Real.log V ≤
      chance S p (fun a => base a ∧ PairTorsion.pairs a ≤ V) := by
  have hV' : (1 : ℝ) < V := by exact_mod_cast hV
  have hPos (a : Finset ℕ) (ha : a ∈ S.powerset) : 0 < PairTorsion.pairs a :=
    pairs_pos a (fun r hr => hS r (Finset.mem_powerset.mp ha hr))
  rw [← expected S p hS]
  refine HitRisk.restrict hp base _ _ ?_ (Real.log_pos hV') ?_
  · intro a ha
    exact Real.log_nonneg (by exact_mod_cast hPos a ha)
  · intro a ha h
    have hPa : (0 : ℝ) < PairTorsion.pairs a := by exact_mod_cast hPos a ha
    have hh := (Real.log_le_log_iff hPa (zero_lt_one.trans hV')).mp h.le
    exact_mod_cast hh

end BPSW.PairMoment
end

/- Adapted from BPSW.HitJoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitPaid BPSW.HitUniform BPSW.HitCoins
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum BPSW.MixSuccess BPSW.CutSample
open BPSW.HitTorsion BPSW.MasterAverage BPSW.HitPool BPSW.HitCharge

namespace BPSW.HitJoint

variable {ι κ : Type*} [Fintype ι] {d : ℕ} {G : Pool ι d}
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {D : Paid G} {T : Finset ℕ} {m J L H k t V : ℕ} {e quota u : ℝ}

set_option maxHeartbeats 550000 in
structure Rates (G : Pool ι d) (u : ℝ) (V : ℕ) where
  α : ℝ
  η : ℝ
  t : ℝ
  ha : 0 < α
  hη : 0 ≤ η
  hη' : η ≤ 1
  hp : ∀ r ∈ G.S, α * links G.I G.w r ≤ G.p r
  hl : ∀ i ∈ G.I, ∀ r ∈ G.w i, 1 / G.p r ≤ η * r
  he : 0 ≤ u
  ht : 0 < t
  hs : t ≤ u^2
  hd : t ≤ u * (G.degree + 1 : ℝ)
  hV : 1 < V
  pair : PairMoment.cost G.S G.p / Real.log V ≤ 1/100
  count : (∑ i ∈ G.S, G.p i) / (G.K + 1 : ℝ) ≤ 1/4
  risk : 2 * budget G.I G.w G.D G.ρ α η / t ≤ 1/5

set_option maxHeartbeats 550000 in
def base (G : Pool ι d) (u : ℝ) (V : ℕ) (E : Finset ℕ → Prop) :=
  HitBase.event (population G) G.I u (fun S => E S ∧ PairTorsion.pairs S ≤ V)

set_option maxHeartbeats 550000 in
theorem mass (b : Rates G u V) (E : Finset ℕ → Prop)
    (h : 99/100 ≤ chance G.S G.p E) :
    53/100 ≤ chance (bits G.S G.I) (population G).p (base G u V E) := by
  have hh := PairMoment.restrict G.S G.p E (fun r hr => (G.highPrime r hr).one_lt)
    G.prob V b.hV
  refine le_trans ?_ (HitDesign.lower G (fun S => E S ∧ PairTorsion.pairs S ≤ V)
    b.ha b.hη b.hη' b.hp b.hl b.he b.ht b.hs b.hd)
  linarith only [hh,h,b.pair,b.count,b.risk]

variable [NeZero d] (s : Scale D r T m J L H k t e quota u)

set_option maxHeartbeats 550000 in
def ready (S : Finset ℕ) : Prop :=
  S.card ≤ G.K → ∀ Q ⊆ S, ∀ hQ : Primes Q, Prepared s Q hQ

set_option maxHeartbeats 550000 in
theorem supply (C : Control V) (U : Input (population G) r T m J)
    {k' : ℕ} (hroom : Room D u s.ζ k') (hl : price C U L H ≤ s.z)
    {a : Finset (ℕ ⊕ ι)} (h : base G u V (ready s) a)
    (X : Finset ℕ) (hx : (X ∩ high (setup G.highPrime G.I) a).card ≤ k') :
    ∃ c : Cut (population G) a,
      Nonempty (Old U (D.F.image G.b) X c L H k t e quota) := by
  obtain ⟨c,hr⟩ := retain D h hx s.hz hroom
  exact ⟨c,HitUniform.old s U c hr (h.1.1.1 h.1.2 c.T c.subT c.hT)
    ((loss_le C U c L H h.1.2 h.1.1.2).trans hl)⟩

omit [∀ b, NeZero (R b)] [NeZero d] in
set_option maxHeartbeats 550000 in
theorem ready_of (S : Finset ℕ) (ha : ∀ i ∈ S, 2 ^ (i-1).factorization 2 ∣ s.A)
    (hl : S.card ≤ G.K → ∀ Q ⊆ S, ∀ hQ : Primes Q,
      HitSieve.Lists (full G) T G.v R D.target s.E s.A L (s.n+s.z) Q hQ) :
    ready s S := by
  intro hc Q hq hQ
  exact ⟨HitExponent.label Q hQ s.A s.bounds.hA (fun i hi => ha i (hq hi)), hl hc Q hq hQ⟩

end BPSW.HitJoint
end

/- Adapted from BPSW.HitPlan in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitPaid BPSW.HitUniform BPSW.HitCoins
open BPSW.WordRange BPSW.WordLabels BPSW.TestSpectrum BPSW.MixSuccess BPSW.CutSample
open BPSW.HitTorsion BPSW.MasterAverage BPSW.HitJoint BPSW.CutExperiment

namespace BPSW.HitPlan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ} [NeZero d] {G : Pool ι d}
    {R : ℕ → ℕ} [∀ b, NeZero (R b)] {r : ∀ b, ℕ → (ZMod (R b))ˣ}
    {D : Paid G} {T : Finset ℕ} {m J L H k t V : ℕ} {e quota u : ℝ}

set_option maxHeartbeats 650000 in
structure Master (D : Paid G) (R : ℕ → ℕ) (T : Finset ℕ) (k t : ℕ) (e quota : ℝ) where
  rate : ℝ
  pos : 0 < rate
  le : rate ≤ 1
  thin : ∀ i ∈ G.S, G.p i ≤ rate
  a : ℕ
  ha : 1 ≤ a
  hp : ∀ i ∈ G.S, G.p i / rate * (i : ℝ) ≤ a
  hw : 2 ≤ G.z
  K : ℕ
  j : ℕ
  u : ℕ
  hpow : G.X ^ j ≤ G.z ^ u
  diag : G.X ^ K * j ^ j ≤ D.F.card ^ j
  B : ℕ
  h : ℕ
  s : ℕ
  Y : ℕ
  hR : ∀ b, R b ≤ Y
  gap : 12 * ((d * 1 * Y ^ s) * (2 ^ (2 * j) * (1 + 2 ^ u * a ^ K))) < t ^ (h*s)
  g : ℕ
  N : ℕ
  del : ℕ
  hq : 0 ≤ quota
  hB : 0 < B
  hD : G.K ≤ B
  hbin : (∑ i ∈ Finset.range (G.K + 1), B.choose i) < g
  hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ D.F.card
  lower : (T.card : ℝ) * rate ^ k * ((N - 1 : ℕ) : ℝ) <
    (1/10 - ((h*s : ℕ) : ℝ) * rate / ((del + 1 : ℕ) : ℝ)) * quota
  need : B ^ h * g ≤ (B - G.K) ^ h * N
  count : (∑ i ∈ G.S, G.p i / rate) / ((K : ℝ)+1) ≤ 1/4

variable (s : Scale D r T m J L H k t e quota u) (b : Rates G u V)
    (C : Control V) (U : Input (population G) r T m J)
    (A : κ → Band (population G)) (M : Master D R T k t e quota)

set_option maxHeartbeats 650000 in
structure Tests (s : Scale D r T m J L H k t e quota u) (C : Control V)
    (U : Input (population G) r T m J) (A : κ → Band (population G))
    (M : Master D R T k t e quota) : Prop where
  cover : WordGap.covers A L H
  pureRoom : ∀ i, room C (A i)
  mixedLoss : price C U L H ≤ s.z
  cutRoom : Room D u s.ζ M.del
  pureFee : (∑ i, Real.sqrt (cost (A i))) ≤ 1/100
  mixedFee : (∑ j ∈ Finset.Ioc m J, fee U j) ≤ 1/100
  sieve : 99/100 ≤ chance G.S G.p (ready s)

include b in
set_option maxHeartbeats 650000 in
theorem plan (h : Tests s C U A M) : Nonempty (Plan U A L H) := by
  have hf : Fintype.card ↥(D.F.image G.b) = D.F.card := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ G.inj]
  refine ⟨{
    F := D.F.image G.b
    nonempty := D.nonempty.image _
    primes := ?_
    disj := ?_
    size := ?_
    p := fun i => G.p i / M.rate
    q := fun _ => M.rate
    factor := fun i => (div_mul_cancel₀ (G.p i) M.pos.ne').symm
    rate := M.rate
    hrate := M.pos.le
    hrate1 := M.le
    bounds := fun i hi => ⟨div_nonneg (G.prob i hi).1 M.pos.le,
      (div_le_one M.pos).mpr (M.thin i hi)⟩
    thin := fun _ _ => ⟨M.pos.le,le_rfl⟩
    θ := 1/10
    hθ := by norm_num
    a := M.a
    ha := M.ha
    hp := M.hp
    hw := M.hw
    K := M.K
    j := M.j
    u := M.u
    hpow := M.hpow
    diag := by rw [hf]; exact M.diag
    Z := 12
    hZ := by decide
    t := t
    B := M.B
    h := M.h
    s := M.s
    Y := M.Y
    hR := M.hR
    gap := M.gap
    g := M.g
    N := M.N
    k := M.del
    step := k
    e := e
    quota := quota
    hq := M.hq
    hB := M.hB
    hD := M.hD
    hbin := M.hbin
    hsmall := by rw [hf]; exact M.hsmall
    lower := M.lower
    need := M.need
    base := base G u V (ready s)
    cover := h.cover
    fits := fun _ _ hb i => fits_of C (A i) hb.1.2 hb.1.1.2 (h.pureRoom i)
    mass := ?_
    supply := fun _ _ ha X _ hx => HitJoint.supply s C U h.cutRoom h.mixedLoss ha X hx }⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.prime i
  · apply Finset.disjoint_left.mpr
    intro j hj hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.disj _ hr i rfl
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact G.hx i
  · change 1/10 + (∑ i ∈ G.S, G.p i / M.rate) / ((M.K : ℝ)+1) + 1 / (↑(12:ℕ) : ℝ) ≤
      chance (bits G.S G.I) (population G).p (base G u V (ready s)) -
        (∑ i, Real.sqrt (cost (A i))) - (∑ j ∈ Finset.Ioc m J, fee U j)
    linarith only [HitJoint.mass b _ h.sieve,M.count,h.pureFee,h.mixedFee]

include b in
set_option maxHeartbeats 650000 in
theorem not_correct_ss (h : Tests s C U A M) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  haveI : Nonempty ι := D.nonempty.to_subtype.map Subtype.val
  obtain ⟨g⟩ := plan s b C U A M h
  exact CutExperiment.not_correct_ss g

end BPSW.HitPlan
end

/- Adapted from BPSW.SieveSample in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitPaid BPSW.HitJoint BPSW.HitUniform
open BPSW.SieveLists BPSW.SieveRough BPSW.MasterAverage BPSW.MasterBernoulli

namespace BPSW.SieveSample

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] {G : Pool ι d}
    {D : Paid G} {T : Finset ℕ} {m J L H k t z Y : ℕ} {e quota u : ℝ}

set_option maxHeartbeats 620000 in
def event (G : Pool ι d) (T : Finset ℕ) (z E A L total Y : ℕ) (S : Finset ℕ) :=
  S.card ≤ G.K → ∀ Q ⊆ S, Lower T d (modulus Q) z E A L total Y

variable (s : Scale D (rep T z) T m J L H k t e quota u)

set_option maxHeartbeats 620000 in
theorem chance_ready (hd : ∀ p ∈ G.S, ¬ p ∣ d)
    (ht : ∀ p ∈ G.S, 2 ^ (p-1).factorization 2 ∣ s.E) (hA : 60 ∣ s.A)
    (hz : 2 ≤ z) (hT : ∀ a ∈ T, 13 < a ∧ a ≤ Y ∧ G.X < a) :
    chance G.S G.p (event G T z s.E s.A L (s.n+s.z) Y) ≤ chance G.S G.p (ready s) := by
  have hall (a) (ha : a ∈ T) : 13 < a ∧ a ≤ Y ∧ a ∉ full G := by
    refine ⟨(hT a ha).1,(hT a ha).2.1,?_⟩
    intro hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact (not_lt.mpr (G.hx i)) (hT _ ha).2.2
  unfold chance
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S h
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp h
    have hh := Finset.mem_powerset.mp hs
    refine Finset.mem_filter.mpr ⟨hs,ready_of s S
      (fun p hp => (ht p (hh hp)).trans s.hA) ?_⟩
    intro hn Q hq hQ
    have hc : d.Coprime (modulus Q) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      exact ((hQ p hp).coprime_iff_not_dvd.mpr (hd p (hh (hq hp)))).symm
    have ho (p) (hp : Nat.Prime p) (h : p ∣ modulus Q) : 2 < p := by
      by_contra! hle
      have hh' : p = 2 := le_antisymm hle hp.two_le
      subst p
      have hbad := Nat.dvd_gcd ((by decide : 2 ∣ SievePaid.small).trans D.hd) h
      rw [hc.gcd_eq_one] at hbad
      exact Nat.prime_two.not_dvd_one hbad
    exact lists hQ D.hd hc ho D.ht D.ht2 s.bounds.hE s.hA hA
      (fun p hp => ht p (hh (hq hp))) hall hz (fun _ ha => SieveRough.eq ha)
      (he hn Q hq) G.v
  · intro S hs _
    exact positive G.prob S (Finset.mem_filter.mp hs).1

end BPSW.SieveSample
end

/- Adapted from BPSW.SieveSubtract in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCoset BPSW.SieveClass BPSW.SieveLists
open BPSW.ShortPair BPSW.ShortRange BPSW.ShortCount BPSW.ShortSieve

namespace BPSW.SieveSubtract

set_option maxHeartbeats 600000 in
def hits (a : ℕ) := (a^2-1).primeFactors

variable {T S Q : Finset ℕ} {d z b A M : ℕ}
    {H : Subgroup (ZMod (modulus Q))ˣ} {x : (ZMod (modulus Q))ˣ}
    {w : ℕ → ℝ} {K : ℝ}

set_option maxHeartbeats 600000 in
structure Screen (T S Q : Finset ℕ) (b d z A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ)
    (x : (ZMod (modulus Q))ˣ) (w : ℕ → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  prime : Primes Q
  bounds : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ K
  support : ∀ a ∈ T, 0 < w a → a.Prime ∧ a ≡ b [MOD d^2] ∧ meets a H x A ∧
    ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ d → ¬ p ∣ modulus Q → p ∣ a^2-1 → p ∈ S

set_option maxHeartbeats 600000 in
noncomputable def lifts (T Q : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ Q, ∑ a ∈ T, if p^2 ∣ a+1 then w a else 0

set_option maxHeartbeats 600000 in
theorem point (h : Screen T S Q b d z A H x w K) {a : ℕ} (ha : a ∈ T) :
    (if Disjoint S (hits a) then w a else 0) ≤
      (if Allowed a b d z A H x then K else 0) +
        ∑ p ∈ Q, if p^2 ∣ a+1 then w a else 0 := by
  have hw := h.bounds a ha
  have hu (p : ℕ) (_ : p ∈ Q) : 0 ≤ if p^2 ∣ a+1 then w a else 0 := by
    split <;> simp [hw.1]
  have hv := Finset.sum_nonneg hu
  have hk : 0 ≤ if Allowed a b d z A H x then K else 0 := by split <;> simp [h.pos]
  split
  · next hs =>
    rcases hw.1.eq_or_lt with he | hp
    · exact he.symm.trans_le (add_nonneg hk hv)
    obtain ⟨hprime,hpaid,hhigh,hmem⟩ := h.support a ha hp
    by_cases hl : ∀ p : ℕ, p.Prime → p ∣ modulus Q → ¬p^2 ∣ a+1
    · have he : Allowed a b d z A H x := by
        refine ⟨hprime,hpaid,hhigh,hl,?_⟩
        intro p hpr hle hd hpn
        by_contra hn
        have hpos := Nat.sub_pos_of_lt (one_lt_pow₀ hprime.one_lt (by decide : 2 ≠ 0))
        exact Finset.disjoint_left.mp hs (hmem p hpr hle hd hn hpn)
          (Nat.mem_primeFactors.mpr ⟨hpr,hpn,hpos.ne'⟩)
      rw [if_pos he]
      exact hw.2.trans (le_add_of_nonneg_right hv)
    · push Not at hl
      obtain ⟨p,hp',hd,hbad⟩ := hl
      have hh : p ∈ Q := by
        have hn := (MasterLaw.squarefree h.prime).ne_zero
        have hh := Nat.mem_primeFactors.mpr ⟨hp',hd,hn⟩
        rwa [show (modulus Q).primeFactors = Q from Nat.primeFactors_prod h.prime] at hh
      refine le_add_of_nonneg_of_le hk ?_
      simpa only [if_pos hbad] using Finset.single_le_sum hu hh
  · exact add_nonneg hk hv

set_option maxHeartbeats 600000 in
theorem subtract (h : Screen T S Q b d z A H x w K) :
    count T w hits S - lifts T Q w ≤ K * (tags T b d z A H x).card := by
  rw [sub_le_iff_le_add,count,lifts,Finset.sum_comm,tags]
  have he : K * ((T.filter fun a => Allowed a b d z A H x).card : ℝ) =
      ∑ a ∈ T, if Allowed a b d z A H x then K else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [he,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ ha => point h ha

set_option maxHeartbeats 600000 in
theorem lower_count (h : Screen T S Q b d z A H x w K)
    (a : Pack S M z) (ha : Valid a) {e m : ℝ} {g : ℕ → ℝ}
    (hu : Error a g e) (he : e < 1)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (hm : 0 ≤ m) :
    m * ((1-e) * model S g) - err (lower a) (price T w hits) g m - lifts T Q w ≤
      K * (tags T b d z A H x).card :=
  le_trans (sub_le_sub (estimate a ha hu he hg hm T w
    (fun i hi => (h.bounds i hi).1) hits).1 le_rfl) (subtract h)

end BPSW.SieveSubtract
end

/- Adapted from BPSW.SieveScreen in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCoset BPSW.SieveClass BPSW.SieveLists
open BPSW.ShortPair BPSW.ShortRange BPSW.ShortCount BPSW.ShortSieve BPSW.SieveSubtract

namespace BPSW.SieveScreen

variable {T Q : Finset ℕ} {d z b A P r : ℕ}
    {H : Subgroup (ZMod (modulus Q))ˣ} {x : (ZMod (modulus Q))ˣ}
    {w : ℕ → ℝ} {K : ℝ}

set_option maxHeartbeats 560000 in
def primes (d P z : ℕ) (Q : Finset ℕ) :=
  (Finset.range (z+1)).filter fun p => p.Prime ∧ ¬p ∣ d ∧ ¬p ∣ modulus Q ∧ p ≠ P

set_option maxHeartbeats 560000 in
noncomputable def density (p : ℕ) : ℝ := 2 / ((p:ℝ)-1)

set_option maxHeartbeats 560000 in
theorem local_bounds (hd : 12 ∣ d) {p : ℕ} (h : p ∈ primes d P z Q) :
    0 ≤ density p ∧ density p ≤ 1/2 ∧ density p ≤ 3/p := by
  obtain ⟨_,hp,hnd,_⟩ := Finset.mem_filter.mp h
  have hh : 5 ≤ p := by
    by_contra! hlt
    have hu : p ∣ 12 := by
      have := hp.two_le
      interval_cases p <;> decide
    exact hnd (hu.trans hd)
  have he : (5:ℝ) ≤ p := by exact_mod_cast hh
  have hpos : (0:ℝ) < p - 1 := by linarith
  unfold density
  refine ⟨by positivity, (div_le_iff₀ hpos).mpr (by linarith),
    (div_le_div_iff₀ hpos (by linarith)).mpr (by linarith)⟩

set_option maxHeartbeats 560000 in
noncomputable def weight (w : ℕ → ℝ) (b d A : ℕ)
    (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ) (a : ℕ) :=
  if a ≡ b [MOD d^2] ∧ meets a H x A then w a else 0

set_option maxHeartbeats 560000 in
structure Raw (T : Finset ℕ) (P : ℕ) (w : ℕ → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  bounds : ∀ a ∈ T, 0 ≤ w a ∧ w a ≤ K
  support : ∀ a ∈ T, 0 < w a → a.Prime ∧ (P.Prime → ¬P ∣ a^2-1)

set_option maxHeartbeats 560000 in
theorem screen (hw : Raw T P w K) (hQ : Primes Q)
    (b d z A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ) :
    Screen T (primes d P z Q) Q b d z A H x (weight w b d A H x) K := by
  refine ⟨hw.pos.le,hQ,?_,?_⟩
  · intro a ha
    unfold weight
    split
    · exact hw.bounds a ha
    · exact ⟨le_rfl,hw.pos.le⟩
  · intro a ha hp
    unfold weight at hp
    split at hp
    · next hu =>
      obtain ⟨hpr,havoid⟩ := hw.support a ha hp
      refine ⟨hpr,hu.1,hu.2,?_⟩
      intro p pp hle hd hq hdiv
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),pp,hd,hq,
        fun h => havoid (h ▸ pp) (h ▸ hdiv)⟩
    · exact False.elim (lt_irrefl _ hp)

set_option maxHeartbeats 560000 in
theorem weights (hd : 12 ∣ d) (P z : ℕ) (Q : Finset ℕ) (hz : 1 ≤ z) (hr : Even r) :
    ∃ a : Pack (primes d P z Q) (z^(2*r+4)) z, Valid a ∧ Error a density (ShortTail.fee r) := by
  exact uniform z hz _ (fun p hp => (Finset.mem_filter.mp hp).2.1)
    (fun p hp => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)) r hr
    density (fun _ h => local_bounds hd h)

end BPSW.SieveScreen
end

