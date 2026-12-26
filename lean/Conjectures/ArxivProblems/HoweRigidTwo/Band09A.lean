import Conjectures.ArxivProblems.HoweRigidTwo.RefinedLists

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


/- Upstream section MixPrimitive. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.PrimitiveCrt RigidTwo.PrimitivePower RigidTwo.WordPad
open RigidTwo.LocalPrescription

namespace RigidTwo.MixPrimitive

theorem exists_character_ratio_pow {T U : Finset ℕ} (hT : Primes T) (hU : Primes U)
    (hdis : Disjoint T U) (χ : NeighbourClass.Char (modulus T))
    (μ : NeighbourClass.Char (modulus U)) {k : ℕ} (hk : 0 < k) (horder : k < orderOf χ) :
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

end RigidTwo.MixPrimitive
end

/- Upstream section MixSpectrum. -/
section
open scoped BigOperators Classical
open Real RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordRange
open RigidTwo.MasterRecord RigidTwo.MixPair RigidTwo.MixTest

namespace RigidTwo.MixSpectrum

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

end RigidTwo.MixSpectrum
end

/- Upstream section MixBucket. -/
section
open scoped BigOperators Classical
open Real RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordRange
open RigidTwo.MasterRecord RigidTwo.MixPair RigidTwo.MixTest RigidTwo.MixSpectrum

namespace RigidTwo.MixBucket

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

end RigidTwo.MixBucket
end

/- Upstream section MixResidue. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt

namespace RigidTwo.MixResidue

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

end RigidTwo.MixResidue
end

/- Upstream section MixIncidence. -/
section
open scoped BigOperators Classical
open Real RigidTwo.MasterCrt RigidTwo.MixSpectrum

namespace RigidTwo.MixIncidence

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

end RigidTwo.MixIncidence
end

/- Upstream section MixCommon. -/
section
open scoped BigOperators Classical
open Real RigidTwo.MasterCrt RigidTwo.MixSpectrum RigidTwo.MixIncidence

namespace RigidTwo.MixCommon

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

open RigidTwo.WordRange RigidTwo.TestSpectrum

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

end RigidTwo.MixCommon
end

/- Upstream section MixInput. -/
section
open scoped BigOperators Classical
open Real RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordRange
open RigidTwo.MixSpectrum RigidTwo.MixIncidence RigidTwo.MixSuccess RigidTwo.MixBucket

namespace RigidTwo.MixInput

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

end RigidTwo.MixInput
end

/- Upstream section CutExperiment. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordRange
open RigidTwo.MasterExperiment RigidTwo.MasterAssembly RigidTwo.MasterAverage
open RigidTwo.CutSample RigidTwo.MixSuccess RigidTwo.WordLabels

namespace RigidTwo.CutExperiment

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

end RigidTwo.CutExperiment
end

/- Upstream section SieveRough. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.MixIncidence

namespace RigidTwo.SieveRough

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

end RigidTwo.SieveRough
end

/- Upstream section HitMoment. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterBernoulli RigidTwo.JointBernoulli

namespace RigidTwo.HitMoment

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

end RigidTwo.HitMoment
end

/- Upstream section HitSpread. -/
section
open scoped BigOperators Classical
open RigidTwo.HitMoment RigidTwo.MasterBernoulli RigidTwo.JointBernoulli

namespace RigidTwo.HitSpread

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

end RigidTwo.HitSpread
end

/- Upstream section HitOverlap. -/
section
open scoped BigOperators Classical
open RigidTwo.HitMoment RigidTwo.HitSpread

namespace RigidTwo.HitOverlap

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

end RigidTwo.HitOverlap
end

/- Upstream section HitPool. -/
section
open scoped BigOperators Classical
open RigidTwo.HitSpread RigidTwo.HitOverlap

namespace RigidTwo.HitPool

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

end RigidTwo.HitPool
end

/- Upstream section HitCoins. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordLabels

namespace RigidTwo.HitCoins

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

end RigidTwo.HitCoins
end

/- Upstream section HitCharge. -/
section
open scoped BigOperators Classical
open RigidTwo.HitOverlap RigidTwo.HitSpread RigidTwo.HitPool RigidTwo.HitCoins

namespace RigidTwo.HitCharge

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

end RigidTwo.HitCharge
end
