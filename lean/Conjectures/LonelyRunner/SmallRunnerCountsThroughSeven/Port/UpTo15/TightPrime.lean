import Mathlib
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.Defs
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.Criterion
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.Tight

/-
MIT License

Copyright (c) 2026 David Silver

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

Source: David H. Silver, The lonely runner conjecture holds for up to twenty runners:
proofs, subproblems, barriers, and formalizations, MIT repository
https://github.com/silverdavi/lonely-runner
pinned commit fd974da2ae3005e88234f4a756561be865078f41.
This is an attributed adaptation of the unconditional k<=6 moving-runner
proof, not a new mathematical bound. The original library uses prior mathematical
results and finite-case methods of the lonely runner literature; see its source
and cited works. The proof of seven total runners is originally due to J. Barajas
and O. Serra, Electronic Journal of Combinatorics 15(1), R48 (2008),
doi:10.37236/772. Upstream formal certificate design and exact arithmetic
proof are by David Silver. This submission only adapts those permitted
sources to the requested presentation and proves the representation/time shift.
Port modifications: ordinary imports, distinct namespace, scoped resource
settings, one true prime proof per module, and splitting large certificate
trees into named constructor subtrees. All original tree expressions
are restored byte-identically when the named subtrees are substituted,
and every original prime checker remains fully verified in the kernel.
The original MIT permission and disclaimer are retained here; punctuation
in the prose quotation marks is typeset. No endorsement is asserted.
-/

namespace LRSevenPort.LonelyRunner

section GeneralPrimeTight

 
private def idxSucc (K : ℕ) (i : Fin K) : ZMod (K + 1) :=
  (((i : ℕ) + 1 : ℕ) : ZMod (K + 1))

private theorem idxSucc_val {K : ℕ} [Fact (Nat.Prime (K + 1))] (i : Fin K) :
    (idxSucc K i).val = (i : ℕ) + 1 := by
  dsimp only [idxSucc]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem idxSucc_ne_zero {K : ℕ} [Fact (Nat.Prime (K + 1))] (i : Fin K) :
    idxSucc K i ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [idxSucc_val, ZMod.val_zero] at hval
  omega

private theorem idxSucc_injective {K : ℕ} [Fact (Nat.Prime (K + 1))] :
    Function.Injective (idxSucc K) := by
  intro i j h
  have hval := congrArg ZMod.val h
  rw [idxSucc_val, idxSucc_val] at hval
  exact Fin.ext (by omega)

private theorem card_erase_zero_succ (K : ℕ) [Fact (Nat.Prime (K + 1))] :
    ((Finset.univ : Finset (ZMod (K + 1))).erase 0).card = K := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card (K + 1)]
  omega

private theorem image_idxSucc_eq (K : ℕ) [Fact (Nat.Prime (K + 1))] :
    (Finset.univ : Finset (Fin K)).image (idxSucc K) =
      (Finset.univ : Finset (ZMod (K + 1))).erase 0 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨idxSucc_ne_zero i, Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injective _ idxSucc_injective, card_erase_zero_succ K,
      Finset.card_univ, Fintype.card_fin]

private theorem prod_idxSucc_eq (K : ℕ) [Fact (Nat.Prime (K + 1))] :
    (∏ i : Fin K, idxSucc K i) = ∏ x ∈ (Finset.univ : Finset (ZMod (K + 1))).erase 0, x := by
  rw [← image_idxSucc_eq K, Finset.prod_image (fun i _ j _ h => idxSucc_injective h)]

private theorem prod_idxSucc_ne_zero (K : ℕ) [Fact (Nat.Prime (K + 1))] :
    (∏ i : Fin K, idxSucc K i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => idxSucc_ne_zero i

private theorem poly_eval_sum_gen {R α : Type*} [CommSemiring R] (S : Finset α)
    (f : α → Polynomial R) (x : R) :
    (∑ m ∈ S, f m).eval x = ∑ m ∈ S, (f m).eval x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem poly_coeff_sum_gen {R α : Type*} [Semiring R] (S : Finset α)
    (f : α → Polynomial R) (k : ℕ) :
    (∑ m ∈ S, f m).coeff k = ∑ m ∈ S, (f m).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]




 
theorem lemma11_zmod_prime {K : ℕ} (hK : 1 ≤ K) [Fact (Nat.Prime (K + 1))]
    (u : Fin K → ZMod (K + 1)) (hu0 : ∃ i, u i = 0) (hunz : ∃ i, u i ≠ 0) :
    ∃ s n : ZMod (K + 1), s ≠ 0 ∧ n ≠ 0 ∧ ∀ i : Fin K,
      s * u i + n * (((i : ℕ) + 1 : ℕ) : ZMod (K + 1)) ≠ 0 ∧
      s * u i + n * (((i : ℕ) + 1 : ℕ) : ZMod (K + 1)) ≠ -1 := by
  classical
  suffices h : ∃ s n : ZMod (K + 1), s ≠ 0 ∧ n ≠ 0 ∧ ∀ i : Fin K,
      s * u i + n * idxSucc K i ≠ 0 ∧ s * u i + n * idxSucc K i ≠ -1 by
    exact h
  by_contra hfail
  set U : Finset (ZMod (K + 1)) := Finset.univ.erase 0
  set G : Finset (ZMod (K + 1)) := U.filter (fun m => ∀ i : Fin K, u i + m * idxSucc K i ≠ 0)
  
  obtain ⟨i₀, hui₀⟩ := hu0
  set S_rem : Finset (Fin K) := Finset.univ.erase i₀
  set badSlope : Fin K → ZMod (K + 1) := fun i => -u i * (idxSucc K i)⁻¹
  have hU_sub : U ⊆ G ∪ S_rem.image badSlope := by
    intro m hmU
    by_cases hmG : m ∈ G
    · exact Finset.mem_union_left _ hmG
    · apply Finset.mem_union_right
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hmU).1
      have hex : ∃ i : Fin K, u i + m * idxSucc K i = 0 := by
        by_contra hall
        push Not at hall
        exact hmG (Finset.mem_filter.mpr ⟨hmU, hall⟩)
      obtain ⟨i, hi⟩ := hex
      have hii₀ : i ≠ i₀ := by
        rintro rfl
        rw [hui₀, zero_add] at hi
        exact mul_ne_zero hm0 (idxSucc_ne_zero i) hi
      have hm_eq : badSlope i = m := by
        have h1 : m * idxSucc K i = -u i := eq_neg_of_add_eq_zero_right hi
        calc badSlope i = (-u i) * (idxSucc K i)⁻¹ := rfl
          _ = (m * idxSucc K i) * (idxSucc K i)⁻¹ := by rw [h1]
          _ = m * (idxSucc K i * (idxSucc K i)⁻¹) := by ring
          _ = m := by rw [mul_inv_cancel₀ (idxSucc_ne_zero i), mul_one]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i⟩, hm_eq⟩
  have hS_card : S_rem.card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hG_pos : 1 ≤ G.card := by
    have h1 : U.card ≤ (G ∪ S_rem.image badSlope).card := Finset.card_le_card hU_sub
    have h2 : (G ∪ S_rem.image badSlope).card ≤ G.card + (S_rem.image badSlope).card :=
      Finset.card_union_le _ _
    have h3 : (S_rem.image badSlope).card ≤ S_rem.card := Finset.card_image_le
    have hUK : U.card = K := card_erase_zero_succ K
    omega
  have hG_le : G.card ≤ K := by
    calc G.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ U)
      _ = K := card_erase_zero_succ K
  
  have hprod_G : ∀ m ∈ G, (∏ i : Fin K, (u i + m * idxSucc K i)) = ∏ i : Fin K, idxSucc K i := by
    intro m hmG
    have hmU : m ∈ U := (Finset.mem_filter.mp hmG).1
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hmU).1
    have hm_good : ∀ i : Fin K, u i + m * idxSucc K i ≠ 0 := (Finset.mem_filter.mp hmG).2
    set fm : Fin K → ZMod (K + 1) := fun i => u i + m * idxSucc K i
    have himg_sub : (Finset.univ : Finset (Fin K)).image fm ⊆ U := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨hm_good i, Finset.mem_univ _⟩
    have hU_sub_img : U ⊆ (Finset.univ : Finset (Fin K)).image fm := by
      intro y hyU
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hyU).1
      set s : ZMod (K + 1) := -y⁻¹
      have hs0 : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hy0)
      have hn0 : s * m ≠ 0 := mul_ne_zero hs0 hm0
      have hsy : s * y = -1 := by
        dsimp only [s]
        rw [neg_mul, inv_mul_cancel₀ hy0]
      have hex_i : ∃ i : Fin K,
          s * u i + (s * m) * idxSucc K i = 0 ∨ s * u i + (s * m) * idxSucc K i = -1 := by
        by_contra hall
        push Not at hall
        exact hfail ⟨s, s * m, hs0, hn0, hall⟩
      obtain ⟨i, hi⟩ := hex_i
      have hfac : s * u i + (s * m) * idxSucc K i = s * fm i := by dsimp only [fm]; ring
      rw [hfac] at hi
      rcases hi with h0 | hm1
      · exact (mul_ne_zero hs0 (hm_good i) h0).elim
      · have hfy : fm i = y := mul_left_cancel₀ hs0 (hm1.trans hsy.symm)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hfy⟩
    have himg_eq : (Finset.univ : Finset (Fin K)).image fm = U :=
      Finset.Subset.antisymm himg_sub hU_sub_img
    have hcard_img : ((Finset.univ : Finset (Fin K)).image fm).card =
        (Finset.univ : Finset (Fin K)).card := by
      rw [himg_eq, card_erase_zero_succ K, Finset.card_univ, Fintype.card_fin]
    have hinj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).InjOn fm :=
      Finset.card_image_iff.mp hcard_img
    have hprod_fm : (∏ x ∈ U, x) = ∏ i : Fin K, fm i := by
      rw [← himg_eq, Finset.prod_image (fun i hi j hj h => hinj hi hj h)]
    exact hprod_fm.symm.trans (prod_idxSucc_eq K).symm
  
  set c : Fin K → ZMod (K + 1) := fun i => u i * (idxSucc K i)⁻¹
  have hc_mul : ∀ (i : Fin K) (x : ZMod (K + 1)),
      (c i + x) * idxSucc K i = u i + x * idxSucc K i := by
    intro i x
    dsimp only [c]
    rw [add_mul, mul_assoc, inv_mul_cancel₀ (idxSucc_ne_zero i), mul_one]
  have hprod_ind : ∀ x : ZMod (K + 1),
      (∏ i : Fin K, (x + c i)) = if x ∈ G then (1 : ZMod (K + 1)) else 0 := by
    intro x
    have hcomm : (∏ i : Fin K, (x + c i)) = ∏ i : Fin K, (c i + x) :=
      Finset.prod_congr rfl fun i _ => add_comm x (c i)
    rw [hcomm]
    by_cases hxG : x ∈ G
    · simp only [hxG, ↓reduceIte]
      apply mul_right_cancel₀ (prod_idxSucc_ne_zero K)
      rw [← Finset.prod_mul_distrib, one_mul]
      have hcongr : (∏ i : Fin K, (c i + x) * idxSucc K i) =
          ∏ i : Fin K, (u i + x * idxSucc K i) :=
        Finset.prod_congr rfl fun i _ => hc_mul i x
      rw [hcongr, hprod_G x hxG]
    · simp only [hxG, ↓reduceIte]
      by_cases hx0 : x = 0
      · subst hx0
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        dsimp only [c]
        rw [hui₀, zero_mul, add_zero]
      · have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
        have hex : ∃ i : Fin K, u i + x * idxSucc K i = 0 := by
          by_contra hall
          push Not at hall
          exact hxG (Finset.mem_filter.mpr ⟨hxU, hall⟩)
        obtain ⟨i, hi⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hmul0 : (c i + x) * idxSucc K i = 0 := (hc_mul i x).trans hi
        exact (mul_eq_zero.mp hmul0).resolve_right (idxSucc_ne_zero i)
  
  set P : Polynomial (ZMod (K + 1)) := ∏ i : Fin K, (Polynomial.X + Polynomial.C (c i))
  set Q : Polynomial (ZMod (K + 1)) :=
    ∑ m ∈ G, (1 - (Polynomial.X - Polynomial.C m) ^ K)
  have hflt : ∀ y : ZMod (K + 1), y ≠ 0 → y ^ K = 1 :=
    fun y hy => by simpa using ZMod.pow_card_sub_one_eq_one hy
  have hP_eval : ∀ x : ZMod (K + 1), P.eval x = if x ∈ G then 1 else 0 := by
    intro x
    dsimp only [P]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact hprod_ind x
  have hQ_eval : ∀ x : ZMod (K + 1), Q.eval x = if x ∈ G then 1 else 0 := by
    intro x
    dsimp only [Q]
    rw [poly_eval_sum_gen]
    have hterm : ∀ m ∈ G,
        ((1 - (Polynomial.X - Polynomial.C m) ^ K : Polynomial (ZMod (K + 1))).eval x) =
          if x = m then (1 : ZMod (K + 1)) else 0 := by
      intro m _
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      by_cases hxm : x = m
      · subst hxm
        rw [sub_self, zero_pow (by omega : K ≠ 0), sub_zero, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      · simp only [hxm, ↓reduceIte]
        rw [hflt (x - m) (sub_ne_zero.mpr hxm), sub_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (c i)
  have hP_deg : P.natDegree = K := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (c i))]
    simp
  have hP_coeffK : P.coeff K = 1 := by
    have hlc : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
    rwa [hP_deg] at hlc
  have hterm_deg : ∀ m : ZMod (K + 1),
      ((1 - (Polynomial.X - Polynomial.C m) ^ K : Polynomial (ZMod (K + 1)))).natDegree ≤ K := by
    intro m
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    have hpow_deg : ((Polynomial.X - Polynomial.C m) ^ K).natDegree = K := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Polynomial.natDegree_one, hpow_deg]
    omega
  have hQ_deg : Q.natDegree ≤ K :=
    (Polynomial.natDegree_sum_le G _).trans (Finset.sup_le fun m _ => hterm_deg m)
  have hPQ_deg : (P - Q).natDegree ≤ K := by
    refine (Polynomial.natDegree_sub_le P Q).trans ?_
    rw [hP_deg]
    exact max_le (le_refl K) hQ_deg
  
  have hPQ : P = Q := by
    by_contra hne
    have hR : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hmem : ∀ x : ZMod (K + 1), x ∈ (P - Q).roots.toFinset := by
      intro x
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hP_eval x, hQ_eval x, sub_self]
    have huniv : (P - Q).roots.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hmem
    have hK1 : K + 1 ≤ (P - Q).roots.card := by
      calc K + 1 = (Finset.univ : Finset (ZMod (K + 1))).card := (ZMod.card (K + 1)).symm
        _ = (P - Q).roots.toFinset.card := by rw [huniv]
        _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
    have hleK : (P - Q).roots.card ≤ K :=
      (Polynomial.card_roots' (P - Q)).trans hPQ_deg
    omega
  
  have hQ_coeffK : Q.coeff K = -(G.card : ZMod (K + 1)) := by
    dsimp only [Q]
    rw [poly_coeff_sum_gen]
    have htc : ∀ m ∈ G,
        (1 - (Polynomial.X - Polynomial.C m) ^ K : Polynomial (ZMod (K + 1))).coeff K = -1 := by
      intro m _
      have hm_monic : ((Polynomial.X - Polynomial.C m) ^ K).Monic :=
        (Polynomial.monic_X_sub_C m).pow K
      have hm_deg : ((Polynomial.X - Polynomial.C m) ^ K).natDegree = K := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hm_cK : ((Polynomial.X - Polynomial.C m) ^ K).coeff K = 1 := by
        have hlc : ((Polynomial.X - Polynomial.C m) ^ K).coeff
            ((Polynomial.X - Polynomial.C m) ^ K).natDegree = 1 := hm_monic.leadingCoeff
        rwa [hm_deg] at hlc
      have hc1 : (1 : Polynomial (ZMod (K + 1))).coeff K = 0 := by
        rw [Polynomial.coeff_one]
        simp [show K ≠ 0 by omega]
      rw [Polynomial.coeff_sub, hc1, hm_cK, zero_sub]
    rw [Finset.sum_congr rfl htc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcard_mod : ((G.card + 1 : ℕ) : ZMod (K + 1)) = 0 := by
    have hcK : P.coeff K = Q.coeff K := congrArg (fun p => p.coeff K) hPQ
    rw [hP_coeffK, hQ_coeffK] at hcK
    push_cast
    rw [hcK, add_neg_cancel]
  have hG_eq_K : G.card = K := by
    have hval := congrArg ZMod.val hcard_mod
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    have hdvd : K + 1 ∣ G.card + 1 := Nat.dvd_of_mod_eq_zero hval
    have hge : K + 1 ≤ G.card + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hG_eq_U : G = U :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ U)
      (by rw [card_erase_zero_succ K, hG_eq_K])
  
  obtain ⟨i₁, hui₁⟩ := hunz
  set m₁ : ZMod (K + 1) := -u i₁ * (idxSucc K i₁)⁻¹
  have hm₁0 : m₁ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hui₁) (inv_ne_zero (idxSucc_ne_zero i₁))
  have hm₁G : m₁ ∈ G := by
    rw [hG_eq_U]
    exact Finset.mem_erase.mpr ⟨hm₁0, Finset.mem_univ m₁⟩
  have hgood₁ : u i₁ + m₁ * idxSucc K i₁ ≠ 0 := (Finset.mem_filter.mp hm₁G).2 i₁
  apply hgood₁
  dsimp only [m₁]
  rw [mul_assoc, inv_mul_cancel₀ (idxSucc_ne_zero i₁), mul_one, add_neg_cancel]

 
private theorem exists_ceil_quot_int (m : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ r : ℤ, 0 ≤ (N : ℤ) * r - m ∧ (N : ℤ) * r - m ≤ (N : ℤ) - 1 := by
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  set q₀ := m / (N : ℤ)
  set rem := m % (N : ℤ)
  have hdiv : (N : ℤ) * q₀ + rem = m := Int.mul_ediv_add_emod m (N : ℤ)
  have hrem0 : 0 ≤ rem := Int.emod_nonneg m hNZ.ne'
  have hremN : rem < (N : ℤ) := Int.emod_lt_of_pos m hNZ
  by_cases h0 : rem = 0
  · refine ⟨q₀, ?_, ?_⟩ <;> omega
  · refine ⟨q₀ + 1, ?_, ?_⟩
    · have : (N : ℤ) * (q₀ + 1) - m = (N : ℤ) - rem := by linarith
      omega
    · have : (N : ℤ) * (q₀ + 1) - m = (N : ℤ) - rem := by linarith
      omega

 
private theorem emod_succ_bounds_of_zmod_ne {K : ℕ} {z : ℤ}
    (h0 : (z : ZMod (K + 1)) ≠ 0) (hm1 : (z : ZMod (K + 1)) ≠ -1) :
    1 ≤ z % ((K + 1 : ℕ) : ℤ) ∧ z % ((K + 1 : ℕ) : ℤ) ≤ (K : ℤ) - 1 := by
  set N : ℤ := ((K + 1 : ℕ) : ℤ)
  have hNpos : 0 < N := by dsimp only [N]; omega
  have hge0 : 0 ≤ z % N := Int.emod_nonneg z hNpos.ne'
  have hltN : z % N < N := Int.emod_lt_of_pos z hNpos
  have hdiv : N * (z / N) + z % N = z := Int.mul_ediv_add_emod z N
  have hne0 : z % N ≠ 0 := by
    intro h
    apply h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z (K + 1)).mpr (Int.dvd_of_emod_eq_zero h)
  have hneK : z % N ≠ (K : ℤ) := by
    intro h
    apply hm1
    have hdvd : ((K + 1 : ℕ) : ℤ) ∣ z + 1 := by
      refine ⟨z / N + 1, ?_⟩
      have hNK : N = (K : ℤ) + 1 := by dsimp only [N]; push_cast; ring
      linarith
    have hzero : ((z + 1 : ℤ) : ZMod (K + 1)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z + 1) (K + 1)).mpr hdvd
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hNK : N = (K : ℤ) + 1 := by dsimp only [N]; push_cast; ring
  omega

 
theorem lemma10_of_residues_gen {K Q : ℕ} (hK : 2 ≤ K) (hQ : K ^ 2 + 1 ≤ Q) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ ((i : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) (s n : ℤ)
    (hC : ∀ i : Fin K,
      1 ≤ (s * x i + n * (((i : ℕ) : ℤ) + 1)) % ((K + 1 : ℕ) : ℤ) ∧
      (s * x i + n * (((i : ℕ) : ℤ) + 1)) % ((K + 1 : ℕ) : ℤ) ≤ (K : ℤ) - 1) :
    ∃ t : ℝ, ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (x i : ℝ)) := by
  set N : ℕ := K + 1
  obtain ⟨r, hr0, hr1⟩ := exists_ceil_quot_int (n * (Q : ℤ)) (N := N) (by omega)
  set δ : ℤ := (N : ℤ) * r - n * (Q : ℤ)
  have hδ0 : 0 ≤ δ := hr0
  have hδK : δ ≤ (K : ℤ) := by
    have hNK : (N : ℤ) - 1 = (K : ℤ) := by dsimp only [N]; push_cast; ring
    linarith
  set ρ : ℤ := (K : ℤ) * δ
  have hρ0 : 0 ≤ ρ := mul_nonneg (by omega) hδ0
  have hρQ : ρ ≤ (Q : ℤ) := by
    have hρK2 : ρ ≤ (K : ℤ) ^ 2 := by
      dsimp only [ρ]
      calc (K : ℤ) * δ ≤ (K : ℤ) * (K : ℤ) := mul_le_mul_of_nonneg_left hδK (by omega)
        _ = (K : ℤ) ^ 2 := (sq (K : ℤ)).symm
    have hQK2 : (K : ℤ) ^ 2 + 1 ≤ (Q : ℤ) := by exact_mod_cast hQ
    linarith
  refine ⟨((s * (Q : ℤ) + (N : ℤ) * r : ℤ) : ℝ) / ((N : ℝ) * (Q : ℝ)), fun i => ?_⟩
  set ii : ℤ := ((i : ℕ) : ℤ) + 1
  have hii1 : (1 : ℤ) ≤ ii := by dsimp only [ii]; omega
  have hiiK : ii ≤ (K : ℤ) := by
    have hi_lt : (i : ℕ) < K := i.2
    dsimp only [ii]; omega
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp (hx i).symm
  have hxi : x i = ii + (Q : ℤ) * a := by linarith
  obtain ⟨hc1, hcK1⟩ := hC i
  set c : ℤ := (s * x i + n * ii) % (N : ℤ)
  set q_div : ℤ := (s * x i + n * ii) / (N : ℤ)
  have hdiv : s * x i + n * ii = (N : ℤ) * q_div + c := (Int.mul_ediv_add_emod _ (N : ℤ)).symm
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hNR : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hQR : (0 : ℝ) < (Q : ℝ) := by
    have : 0 < K ^ 2 + 1 := by positivity
    exact_mod_cast lt_of_lt_of_le this hQ
  have hiρ0 : 0 ≤ ii * ρ := mul_nonneg (by omega) hρ0
  have hiρ1 : ii * ρ ≤ (K : ℤ) * (Q : ℤ) := by nlinarith
  have hiρ0R : (0 : ℝ) ≤ (ii : ℝ) * (ρ : ℝ) := by exact_mod_cast hiρ0
  have hiρ1R : (ii : ℝ) * (ρ : ℝ) ≤ (K : ℝ) * (Q : ℝ) := by exact_mod_cast hiρ1
  have hf0 : (0 : ℝ) ≤ (ii : ℝ) * (ρ : ℝ) / ((K : ℝ) * (N : ℝ) * (Q : ℝ)) := by positivity
  have hf1 : (ii : ℝ) * (ρ : ℝ) / ((K : ℝ) * (N : ℝ) * (Q : ℝ)) ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNR]
    nlinarith
  have hcR : (c : ℝ) =
      (s : ℝ) * ((ii : ℝ) + (Q : ℝ) * (a : ℝ)) + (n : ℝ) * (ii : ℝ) - (N : ℝ) * (q_div : ℝ) := by
    have : ((s * x i + n * ii : ℤ) : ℝ) = (((N : ℤ) * q_div + c : ℤ) : ℝ) := by rw [hdiv]
    rw [hxi] at this
    push_cast at this
    linarith
  have hρR : (ρ : ℝ) = (K : ℝ) * ((N : ℝ) * (r : ℝ) - (n : ℝ) * (Q : ℝ)) := by
    dsimp only [ρ, δ]; push_cast; ring
  have he : ((s * (Q : ℤ) + (N : ℤ) * r : ℤ) : ℝ) / ((N : ℝ) * (Q : ℝ)) * (x i : ℝ) =
      ((q_div + r * a : ℤ) : ℝ) +
        ((c : ℝ) / (N : ℝ) + (ii : ℝ) * (ρ : ℝ) / ((K : ℝ) * (N : ℝ) * (Q : ℝ))) := by
    rw [hcR, hρR, hxi]
    push_cast
    field_simp
    ring
  rw [he]
  have hc1R : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hcKR : (c : ℝ) ≤ (K : ℝ) - 1 := by exact_mod_cast hcK1
  have hNR_eq : (N : ℝ) = (K : ℝ) + 1 := by dsimp only [N]; push_cast; ring
  apply le_dist1_of_mem (q_div + r * a)
  · have h1 : 1 / (N : ℝ) ≤ (c : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hc1R hNR.le
    rw [← hNR_eq]
    linarith
  · have h2 : (c : ℝ) / (N : ℝ) ≤ ((K : ℝ) - 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcKR hNR.le
    have hsum_top : ((K : ℝ) - 1) / (N : ℝ) + 1 / (N : ℝ) = 1 - 1 / ((K : ℝ) + 1) := by
      rw [hNR_eq]
      field_simp
      ring
    linarith



 
theorem tight_of_succ_prime {K : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime (K + 1)) :
    Tight K (K ^ 2 + 1) := by
  have : Fact (Nat.Prime (K + 1)) := ⟨hp⟩
  intro Q hQ _ x hx hnd
  by_cases hz : ∃ i : Fin K, ((K + 1 : ℕ) : ℤ) ∣ x i
  · have hK2 : 2 ≤ K := by
      by_contra hlt2
      have hK1 : K = 1 := by omega
      subst hK1
      obtain ⟨i₀, hi₀⟩ := hz
      apply hnd
      intro j
      have hj : j = i₀ := Subsingleton.elim j i₀
      rwa [hj]
    set u : Fin K → ZMod (K + 1) := fun i => (x i : ZMod (K + 1))
    have hu0 : ∃ i : Fin K, u i = 0 := by
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (K + 1)).mpr hi⟩
    have hunz : ∃ i : Fin K, u i ≠ 0 := by
      have : ∃ i : Fin K, ¬ ((K + 1 : ℕ) : ℤ) ∣ x i := by
        by_contra h; push Not at h; exact hnd h
      obtain ⟨i, hi⟩ := this
      exact ⟨i, fun h => hi ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (K + 1)).mp h)⟩
    obtain ⟨s, n, -, -, hsn⟩ := lemma11_zmod_prime hK u hu0 hunz
    refine lemma10_of_residues_gen hK2 hQ hx (s.val : ℤ) (n.val : ℤ) fun i => ?_
    obtain ⟨h0, hm1⟩ := hsn i
    have hcast : (((s.val : ℤ) * x i + (n.val : ℤ) * (((i : ℕ) : ℤ) + 1) : ℤ) : ZMod (K + 1)) =
        s * u i + n * (((i : ℕ) + 1 : ℕ) : ZMod (K + 1)) := by
      dsimp only [u]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    exact emod_succ_bounds_of_zmod_ne (by rwa [hcast]) (by rwa [hcast])
  · refine ⟨1 / ((K : ℝ) + 1), fun i => ?_⟩
    have hnd_i : ¬ ((K + 1 : ℕ) : ℤ) ∣ x i := fun h => hz ⟨i, h⟩
    have h1 := le_dist1_div_of_not_dvd (Nat.succ_pos K) hnd_i
    have hN : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rwa [hN] at h1


 
theorem tight_of_succ_prime_ge {K Q0 : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime (K + 1))
    (hQ0 : K ^ 2 + 1 ≤ Q0) : Tight K Q0 :=
  fun Q hQ => tight_of_succ_prime hK hp Q (le_trans hQ0 hQ)

end GeneralPrimeTight

 

 
theorem tight_2_5 : Tight 2 5 :=
  tight_of_succ_prime (by decide) (by norm_num)

 
theorem tight_4_17 : Tight 4 17 :=
  tight_of_succ_prime (by decide) (by norm_num)

 
theorem tight_6_37 : Tight 6 37 :=
  tight_of_succ_prime (by decide) (by norm_num)

 
theorem tight_10_101 : Tight 10 101 :=
  tight_of_succ_prime (by decide) (by norm_num)

 
theorem tight_12_145 : Tight 12 145 :=
  tight_of_succ_prime (by decide) (by norm_num)

 
theorem tight_16_257_from_gen : Tight 16 257 :=
  tight_of_succ_prime (by decide) (by norm_num)

end LRSevenPort.LonelyRunner
