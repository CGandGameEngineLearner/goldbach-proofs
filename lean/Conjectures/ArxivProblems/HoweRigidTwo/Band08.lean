import Conjectures.ArxivProblems.HoweRigidTwo.Band08A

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


/- Upstream section MixMarkov. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterAverage RigidTwo.MasterBernoulli RigidTwo.JointBernoulli

namespace RigidTwo.MixMarkov

variable {α β κ : Type*} {M : Finset β} {p : β → ℝ}

theorem union (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (I : Finset κ)
    (event : Finset β → Prop) (E : κ → Finset β → Prop)
    (h : ∀ a ∈ M.powerset, event a → ∃ j ∈ I, E j a)
    {t : ℝ} (ht : ∀ j ∈ I, chance M p (E j) ≤ t) :
    chance M p event ≤ I.card * t := by
  let f (a : Finset β) (j : κ) := if E j a then bernoulliWeight M p a else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ j ∈ I, f a j := by
      unfold chance
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun a ha => ?_
      have hn (j) (_ : j ∈ I) : 0 ≤ f a j := ite_nonneg (positive hp a ha) le_rfl
      split
      · next he =>
          obtain ⟨j,hj,hE⟩ := h a ha he
          exact (show bernoulliWeight M p a = f a j from (if_pos hE).symm).trans_le
            (Finset.single_le_sum hn hj)
      · exact Finset.sum_nonneg hn
    _ = ∑ j ∈ I, chance M p (E j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _j ∈ I, t := Finset.sum_le_sum ht
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem count (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (U : Finset α)
    (D : Finset β → Finset α)
    (hs : ∀ a ∈ M.powerset, D a ⊆ U)
    {t : ℝ} (ht : ∀ x ∈ U, chance M p (fun a => x ∈ D a) ≤ t)
    {T : ℝ} (hT : 0 < T) :
    chance M p (fun a => T ≤ (D a).card) ≤ U.card * t / T := by
  let event := fun a => T ≤ ((D a).card : ℝ)
  let f (a : Finset β) (x : α) := if x ∈ D a then bernoulliWeight M p a else 0
  change chance M p event ≤ _
  rw [le_div_iff₀ hT]
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ x ∈ U, f a x := by
      unfold chance
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have he : U.filter (fun x => x ∈ D a) = D a := by
        ext x
        exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => hs a ha h)
      unfold f
      rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_comm]
      split
      · next h => exact mul_le_mul_of_nonneg_right h (positive hp a ha)
      · rw [mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (positive hp a ha)
    _ = ∑ x ∈ U, chance M p (fun a => x ∈ D a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold chance
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : x ∈ D a <;> simp [f,h]
    _ ≤ ∑ _x ∈ U, t := Finset.sum_le_sum ht
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end RigidTwo.MixMarkov
end

/- Upstream section MixPair. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordRange
open RigidTwo.NeighbourSupport RigidTwo.MasterRecord
open RigidTwo.MasterAverage RigidTwo.JointBernoulli

namespace RigidTwo.MixPair

variable {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ}
    {l : Labels M} (P : Population ι l d)

def close (z : ℕ → ℂ) (a : Finset β) : Prop :=
  ∃ c : Cut P a, (∑ i ∈ c.C.image P.b, ‖z i - 1‖ ^ 2) ≤ 4 * c.δ

def means (z : ℕ → ℂ) (j : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < j →
    ‖∑ i, z (P.b i) ^ k‖ ≤ (Fintype.card ι : ℝ) / (j : ℝ) ^ 2

theorem rare (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) {j : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (h : means P z j) :
    chance M P.p (close P z) ≤ (8 * 32 ^ P.s) / (j : ℝ) ^ P.s := by
  let E := M.powerset.filter (close P z)
  have hc (a) (ha : a ∈ E) := (Finset.mem_filter.mp ha).2
  let c (a) (ha : a ∈ E) := Classical.choose (hc a ha)
  let B (a : Finset β) := if ha : a ∈ E then (c a ha).B else ∅
  let C (a : Finset β) := if ha : a ∈ E then (c a ha).C else ∅
  unfold chance
  rw [le_div_iff₀ (by positivity)]
  refine TestRms.rare M P.p P.labels E B C (fun _ => 1) (Finset.filter_subset _ _)
    P.prob ?_ ?_ P.hR P.hρ P.rate ?_ (D := P.width) (L := P.D)
    (fun _ _ i _ => P.hwid i) ?_ (fun i => z (P.b i)) (fun i => hz _) hj h ?_
  · intro a ha
    simpa only [B,C,dif_pos ha] using (c a ha).sub
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).induced
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).marginal
  · intro a ha
    simpa only [B,dif_pos ha] using (c a ha).degree
  · intro a ha
    simp only [B,C,dif_pos ha]
    have he : (∑ i ∈ (c a ha).C.image P.b, ‖z i - 1‖ ^ 2) ≤ 4 * (c a ha).δ :=
      Classical.choose_spec (hc a ha)
    rw [Finset.sum_image P.inj.injOn] at he
    have hh := (c a ha).room
    have hm : (j : ℝ)^2 ≤ (P.qmax : ℝ)^2 := by gcongr
    have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 400 * (j : ℝ)^2)
    have h2 := mul_le_mul_of_nonneg_right hm (c a ha).positive
    have h3 : 0 ≤ (P.m : ℝ) * P.D := by positivity
    linarith only [h1,h2,h3,hh]

variable {R : ℕ → ℕ} (r : ∀ a, ℕ → (ZMod (R a))ˣ)

noncomputable def ratio {a b : ℕ} (χ : Ch (R a)) (μ : Ch (R b)) (i : ℕ) :=
  χ (Additive.ofMul (r a i)) / μ (Additive.ofMul (r b i))

theorem ratio_norm {a b : ℕ} (χ : Ch (R a)) (μ : Ch (R b)) (i : ℕ) :
    ‖ratio r χ μ i‖ = 1 := by
  rw [ratio,norm_div,AddChar.norm_apply,AddChar.norm_apply,div_one]

noncomputable def bucket (R : ℕ → ℕ) (J j a : ℕ) :=
  Finset.univ.filter fun χ : Ch (R a) => min (orderOf χ) J = j

noncomputable def pairs (T : Finset ℕ) (J j : ℕ) (a : Finset β) :=
  (T ×ˢ T).filter fun ab : ℕ × ℕ =>
    ∃ χ : Ch (R ab.1), χ ∈ bucket R J j ab.1 ∧ ∃ μ : Ch (R ab.2), μ ∈ bucket R J j ab.2 ∧
      means P (ratio r (a := ab.1) (b := ab.2) χ μ) j ∧ close P (ratio r (a := ab.1) (b := ab.2) χ μ) a

theorem price_one (T : Finset ℕ) {J j C : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (hc : ∀ a ∈ T, (bucket R J j a).card ≤ C)
    (ab : ℕ × ℕ) (hab : ab ∈ T ×ˢ T) :
    chance M P.p (fun a => ab ∈ pairs P r T J j a) ≤
      ((C : ℝ) * C) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s) := by
  let V := bucket R J j ab.1 ×ˢ bucket R J j ab.2
  let I := V.filter (fun v => means P (ratio r v.1 v.2) j)
  have hc' : I.card ≤ C * C := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    unfold V
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hc _ (Finset.mem_product.mp hab).1) (hc _ (Finset.mem_product.mp hab).2)
  refine le_trans (MixMarkov.union P.prob I _ (fun v => close P (ratio r v.1 v.2))
    ?_ (fun v hv => rare P _ (ratio_norm r v.1 v.2) hj hmax (Finset.mem_filter.mp hv).2)) ?_
  · intro a ha he
    obtain ⟨χ,hχ,μ,hμ,hz,hclose⟩ := (Finset.mem_filter.mp he).2
    exact ⟨(χ,μ),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hχ,hμ⟩,hz⟩,hclose⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)

theorem price (T : Finset ℕ) {J j C : ℕ} (hj : 0 < j) (hmax : j ≤ P.qmax)
    (hc : ∀ a ∈ T, (bucket R J j a).card ≤ C) {t : ℝ} (ht : 0 < t) :
    chance M P.p (fun a => t ≤ (pairs P r T J j a).card) ≤
      ((T.card : ℝ) * T.card) * (((C : ℝ) * C) * (8 * 32 ^ P.s / (j : ℝ) ^ P.s)) / t := by
  have he := MixMarkov.count P.prob (T ×ˢ T) (pairs P r T J j)
    (fun _ _ => Finset.filter_subset _ _) (price_one P r T hj hmax hc) ht
  rwa [Finset.card_product,Nat.cast_mul] at he

end RigidTwo.MixPair
end

/- Upstream section MixFibre. -/
section
open scoped BigOperators Classical

namespace RigidTwo.MixFibre

variable {α κ τ : Type*}

theorem layers (T : Finset α) (I : Finset κ) (V : κ → Finset τ)
    (matchAt : κ → τ → α → Prop) (pairs : κ → Finset (α × α))
    (price limit : κ → ℝ)
    (hw : ∀ j ∈ I, ((V j).card : ℝ) ≤ limit j)
    (hp : ∀ j ∈ I, 0 ≤ price j)
    (hc : ∀ j ∈ I, ((pairs j).card : ℝ) ≤ price j ^ 2)
    (hh : ∀ j ∈ I, ∀ v ∈ V j, ∀ a ∈ T, matchAt j v a → ∀ b ∈ T,
      matchAt j v b → (a,b) ∈ pairs j) :
    ∃ Z : Finset α, (Z.card : ℝ) ≤ ∑ j ∈ I, limit j * price j ∧
      ∀ a ∈ T, a ∉ Z → ∀ j ∈ I, ∀ v ∈ V j, ¬ matchAt j v a := by
  let F (j : κ) (v : τ) := T.filter (matchAt j v)
  let S (j : κ) := (V j).biUnion (F j)
  have bound (j) (hj : j ∈ I) (v) (hv : v ∈ V j) : ((F j v).card : ℝ) ≤ price j := by
    have hs : F j v ×ˢ F j v ⊆ pairs j := by
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      exact hh j hj v hv a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
        b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    have hcard := Finset.card_le_card hs
    rw [Finset.card_product, ← sq] at hcard
    have hsq : ((F j v).card : ℝ) ^ 2 ≤ (pairs j).card := by exact_mod_cast hcard
    exact (Real.le_sqrt_of_sq_le (hsq.trans (hc j hj))).trans_eq (Real.sqrt_sq (hp j hj))
  refine ⟨I.biUnion S,?_,?_⟩
  · calc
      _ ≤ ∑ j ∈ I, ((S j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        calc
          _ ≤ ∑ v ∈ V j, ((F j v).card : ℝ) := by
            unfold S
            exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ V j, price j := Finset.sum_le_sum (bound j hj)
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hw j hj) (hp j hj)
  · intro a ha hn j hj v hv he
    exact hn (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr
      ⟨v,hv,Finset.mem_filter.mpr ⟨ha,he⟩⟩⟩)

private theorem pair_point (t x y : ℂ) (ht : ‖t‖ = 1) (hy : ‖y‖ = 1) :
    ‖x / y - 1‖ ^ 2 ≤ 2 * ‖1 - t*x‖ ^ 2 + 2 * ‖1 - t*y‖ ^ 2 := by
  have hn := norm_ne_zero_iff.mp (by rw [hy]; norm_num : ‖y‖ ≠ 0)
  have he : ‖x / y - 1‖ = ‖t*x - t*y‖ := by
    rw [div_sub_one hn,norm_div,hy,div_one,← mul_sub,norm_mul,ht,one_mul]
  have hh : ‖t*x - t*y‖ ≤ ‖1 - t*x‖ + ‖1 - t*y‖ := by
    rw [norm_sub_rev 1 (t*x)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  nlinarith only [sq_nonneg (‖1 - t*x‖ - ‖1 - t*y‖)]

theorem pair (S : Finset α) (t x y : α → ℂ) (ht : ∀ i, ‖t i‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) {ε : ℝ}
    (hx : (∑ i ∈ S, ‖1 - t i * x i‖ ^ 2) < ε)
    (hy' : (∑ i ∈ S, ‖1 - t i * y i‖ ^ 2) < ε) :
    (∑ i ∈ S, ‖x i / y i - 1‖ ^ 2) < 4 * ε := by
  refine lt_of_le_of_lt (Finset.sum_le_sum (s := S)
    (fun i _ => pair_point (t i) (x i) (y i) (ht i) (hy i))) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [hx,hy']

private theorem pow_bound (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖1 - z^m‖ ≤ (m : ℝ) * ‖1-z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    calc
      _ = ‖(1-z) + z * (1-z^m)‖ := by congr 1; ring
      _ ≤ ‖1-z‖ + ‖z * (1-z^m)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul, hz, one_mul]; exact add_le_add le_rfl ih

open RigidTwo.MasterRecord RigidTwo.NeighbourSupport RigidTwo.LocalPrescription

variable {d Q R : ℕ} {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]

theorem power_gap (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (S : Finset ℕ)
    (u : ℕ → (ZMod d)ˣ) (y : ℕ → (ZMod Q)ˣ) (r : ℕ → (ZMod R)ˣ)
    {δ ε : ℝ} {L H m : ℕ}
    (hg : ∀ (ψ : Ch d) (ν : Ch Q),
      (∑ i ∈ S, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i))‖ ^ 2)
        ≤ δ → mass ρ ν ≤ L ∨ H < mass ρ ν)
    (ψ : Ch d) (ν : Ch Q) (χ : Ch R) (hm : orderOf χ = m)
    (hs : (m : ℝ)^2 * ε ≤ δ) (hν : mass ρ ν ≤ H)
    (h : (∑ i ∈ S, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i)) *
      χ (Additive.ofMul (r i))‖ ^ 2) < ε) :
    mass ρ (ν ^ m) ≤ L := by
  have hk : χ ^ m = 1 := hm ▸ pow_orderOf_eq_one χ
  have hl : mass ρ (ν ^ m) ≤ mass ρ ν := by
    unfold mass
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [map_pow]
    exact Nat.le_of_dvd (orderOf_pos _) (orderOf_pow_dvd m)
  refine (hg (ψ ^ m) (ν ^ m) ?_).resolve_right (not_lt.mpr (hl.trans hν))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h.le (sq_nonneg (m : ℝ))).trans hs)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let z := ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (y i)) * χ (Additive.ofMul (r i))
  have hz : ‖z‖ = 1 := by simp [z,AddChar.norm_apply]
  have he := pow_le_pow_left₀ (norm_nonneg _) (pow_bound z hz m) 2
  simpa only [z,mul_pow,← AddChar.pow_apply,hk,AddChar.one_apply,mul_one] using he

end RigidTwo.MixFibre
end

/- Upstream section MixCount. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.LocalPrescription RigidTwo.NeighbourSupport

namespace RigidTwo.MixCount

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

end RigidTwo.MixCount
end

/- Upstream section MixTest. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordRange
open RigidTwo.NeighbourSupport RigidTwo.MasterRecord
open RigidTwo.MasterAverage RigidTwo.JointBernoulli RigidTwo.MixPair

namespace RigidTwo.MixTest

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

end RigidTwo.MixTest
end

/- Upstream section WordProject. -/
section
open scoped BigOperators Classical
open RigidTwo.TestSpectrum RigidTwo.WordLabels
open RigidTwo.MasterAverage RigidTwo.MasterBernoulli RigidTwo.JointBernoulli

namespace RigidTwo.WordProject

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

end RigidTwo.WordProject
end

/- Upstream section MixSuccess. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordRange
open RigidTwo.NeighbourSupport RigidTwo.MasterRecord
open RigidTwo.MasterAverage RigidTwo.JointBernoulli RigidTwo.MixPair RigidTwo.MixTest

namespace RigidTwo.MixSuccess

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

end RigidTwo.MixSuccess
end

/- Upstream section CutSample. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.TestSpectrum RigidTwo.WordRange
open RigidTwo.MasterPlacement RigidTwo.MasterDeletion RigidTwo.MixSuccess
open RigidTwo.NeighbourSupport RigidTwo.NeighbourFullNeighbours RigidTwo.NeighbourProduct

namespace RigidTwo.CutSample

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
  hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  ht : Residues target
  ht2 : target ^ 2 ≡ 1 [MOD d]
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

end RigidTwo.CutSample
end

/- Upstream section HitSieve. -/
section
open scoped BigOperators Classical
open RigidTwo.NeighbourClass RigidTwo.NeighbourSupport RigidTwo.OldProjection
open RigidTwo.LocalImage RigidTwo.OldPowerImage RigidTwo.MasterCrt

namespace RigidTwo.HitSieve

variable {d Q : ℕ} [NeZero d] [NeZero Q]
    {R : ℕ → ℕ} [∀ a, NeZero (R a)]
    {r : ∀ a, ℕ → (ZMod (R a))ˣ} {T B F W : Finset ℕ}
    {u : ℕ → (ZMod d)ˣ} {v : ℕ → (ZMod Q)ˣ}
    {target E A L total Y k X : ℕ} {p ε cap : ℝ}

set_option maxHeartbeats 560000 in
def Lists (W T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (R : ℕ → ℕ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (target E A L total : ℕ) (S : Finset ℕ) (hS : Primes S) (s : ℕ) (ε : ℝ) : Prop :=
  16 * E ≤ A ∧ (E:ℝ)^2 * ε ≤ s ∧
  ∀ B ⊆ W, s ≤ B.card → 0 < B.card →
    ∀ v : ℕ → (ZMod (modulus S))ˣ, (∀ i ∈ B, (v i : ZMod (modulus S)) = i) →
  ∀ (m : ↥S → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ L^2 →
    let K := localImage (split hS).symm m
    (powerImage K E).index ≤ L^2 * Nat.card {z : (ZMod (modulus S))ˣ // z ^ E = 1} →
    ∀ g : oldGroup (ZMod d)ˣ K E, (∃ J ⊆ B, Odd J.card ∧ (∏ i ∈ J, labels K E u v i) = g) →
      ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U,
        Eligible B target a (R a) K E (g ^ oddPart E) ∧ Symbols.Clean B (labels K E u v) (r a)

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
    {s : ℕ} (hB' : s ≤ B.card) (hv : ∀ i ∈ B, (v i : ZMod (modulus S)) = i)
    (hlists : Lists W T u R r target E A L total S hS s ε) :
    primeLists (split hS).symm B T u v R r target E A L total p (1 - (1-p)^A) ε := by
  have hd : 0 < d := NeZero.pos _
  have hq : 0 < modulus S := NeZero.pos _
  refine OldPrimeList.of_eligible (split hS).symm B T u v R r target E A L total k Y
    p _ ε b.he hes hs b.hp b.hp1 hlists.1 b.hE
    (hlists.2.1.trans (Nat.cast_le.mpr hB')) b.half ?_ ?_ hY hrough
    (fun a ha i hi => hlift a ha i (hB hi)) ?_
  · refine le_trans ?_ b.coll
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity)) (sq_nonneg _)
  · refine lt_of_le_of_lt ?_ b.hlog
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (Nat.mul_le_mul_left d (Nat.mul_le_mul_right Y hQ))) (by norm_num))) (by positivity)
  · exact hlists.2.2 B hB hB' hs v hv

end RigidTwo.HitSieve
end

/- Upstream section SieveLift. -/
section
open scoped BigOperators Classical
open RigidTwo.NeighbourFullNeighbours

namespace RigidTwo.SieveLift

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

end RigidTwo.SieveLift
end

/- Upstream section SievePaid. -/
section
open scoped BigOperators Classical
open RigidTwo.NeighbourFullNeighbours RigidTwo.SieveLift

namespace RigidTwo.SievePaid

set_option maxHeartbeats 480000 in
abbrev small := 8 * 3 * 5 * 7 * 11 * 13

variable {a b d t A : ℕ}

set_option maxHeartbeats 480000 in
theorem residues (ht : Residues t) (ha : a ≡ t [MOD small]) : Residues a := by
  have hh (r : ℕ) (hr : r ∣ small) : a % r = t % r := ha.of_dvd hr
  exact ⟨(hh 8 (by decide)).trans ht.1,
    (hh 3 (by decide)).trans ht.2.1,
    (hh 5 (by decide)).trans ht.2.2.1,
    (hh 7 (by decide)).trans ht.2.2.2.1,
    (hh 11 (by decide)).trans ht.2.2.2.2.1,
    (hh 13 (by decide)).trans ht.2.2.2.2.2⟩

end RigidTwo.SievePaid
end

/- Upstream section HitExponent. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt

namespace RigidTwo.HitExponent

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

end RigidTwo.HitExponent
end

/- Upstream section SieveCoset. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt

namespace RigidTwo.SieveCoset

variable {Q A E a p : ℕ}

set_option maxHeartbeats 480000 in
def meets (a : ℕ) (H : Subgroup (ZMod Q)ˣ) (x : (ZMod Q)ˣ) (A : ℕ) : Prop :=
  ∃ y ∈ H, (a : ZMod Q) * (↑(x ^ A * y) : ZMod Q) + 1 = 0

def oddOrder (H : Subgroup (ZMod Q)ˣ) : Prop :=
  ∃ n : ℕ, Odd n ∧ ∀ y ∈ H, y ^ n = 1

def powers (H : Subgroup (ZMod Q)ˣ) (E : ℕ) :=
  (∀ y ∈ H, ∃ z : (ZMod Q)ˣ, z ^ E = y) ∧ oddOrder H

end RigidTwo.SieveCoset
end
