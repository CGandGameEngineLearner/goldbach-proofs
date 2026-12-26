import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band06A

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


/- Upstream section PrimitivePair. -/
section
open scoped BigOperators ComplexConjugate Classical

namespace FiveCycle.PrimitivePair

private theorem inv_eq_conj {m : ℕ} (f : DirichletCharacter ℂ m) (x : ZMod m) :
    f⁻¹ x = conj (f x) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · apply Complex.inv_eq_conj
    rw [← hx.unit_spec]
    exact f.unit_norm_eq_one hx.unit
  · rw [f.map_nonunit hx, inv_zero, map_zero]

private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

theorem sum_full_eq_zero {m n : ℕ} [NeZero m] [NeZero n]
    (f : DirichletCharacter ℂ m) (g : DirichletCharacter ℂ n)
    (hf : f.IsPrimitive) (hg : g.IsPrimitive) (hne : m ≠ n) :
    (∑ i ∈ Finset.range (m * n), f (i : ZMod m) * conj (g (i : ZMod n))) = 0 := by
  letI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let dm : m ∣ m * n := dvd_mul_right m n
  let dn : n ∣ m * n := dvd_mul_left n m
  let F : DirichletCharacter ℂ (m * n) := DirichletCharacter.changeLevel dm f
  let G : DirichletCharacter ℂ (m * n) := DirichletCharacter.changeLevel dn g
  have hF : F.conductor = m := (f.conductor_changeLevel dm).trans hf
  have hG : G.conductor = n := (g.conductor_changeLevel dn).trans hg
  have hFG : F ≠ G := fun h => hne (hF.symm.trans ((congrArg DirichletCharacter.conductor h).trans hG))
  let w := F * G⁻¹
  have hSum : (∑ z : ZMod (m * n), w z) = 0 :=
    MulChar.sum_eq_zero_of_ne_one (fun h => hFG (mul_inv_eq_one.mp h))
  have hAt (i : ℕ) : f (i : ZMod m) * conj (g (i : ZMod n)) = w (i : ZMod (m * n)) := by
    by_cases hi : IsUnit (i : ZMod (m * n))
    · have hCoprime : IsCoprime (i : ℤ) ((m * n : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ _).mp hi)
      have hfi : F (i : ZMod (m * n)) = f (i : ZMod m) := by
        simpa only [Int.cast_natCast] using f.changeLevel_eq_cast_of_dvd' dm hCoprime
      have hgi : G (i : ZMod (m * n)) = g (i : ZMod n) := by
        simpa only [Int.cast_natCast] using g.changeLevel_eq_cast_of_dvd' dn hCoprime
      change _ = (F * G⁻¹) (i : ZMod (m * n))
      rw [MulChar.mul_apply, inv_eq_conj, hfi, hgi]
    · rw [w.map_nonunit hi]
      by_cases him : i.Coprime m
      · have hin : ¬ i.Coprime n := fun h =>
          hi ((ZMod.isUnit_iff_coprime _ _).mpr (him.mul_right h))
        rw [g.map_nonunit (fun h => hin ((ZMod.isUnit_iff_coprime _ _).mp h)), map_zero, mul_zero]
      · rw [f.map_nonunit (fun h => him ((ZMod.isUnit_iff_coprime _ _).mp h)), zero_mul]
  calc
    _ = ∑ i ∈ Finset.range (m * n), w (i : ZMod (m * n)) :=
      Finset.sum_congr rfl fun i _ => hAt i
    _ = ∑ z : ZMod (m * n), w z := sum_range_eq_sum_zmod _
    _ = _ := hSum

theorem partial_le {m n : ℕ} [NeZero m] [NeZero n]
    (f : DirichletCharacter ℂ m) (g : DirichletCharacter ℂ n)
    (hf : f.IsPrimitive) (hg : g.IsPrimitive) (hne : m ≠ n) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, f (i : ZMod m) * conj (g (i : ZMod n))‖ ≤ ((m * n : ℕ) : ℝ) := by
  refine PeriodRemainder.pair_le (fun i => f (i : ZMod m)) (fun i => g (i : ZMod n)) m n
    (NeZero.pos m) (NeZero.pos n) ?_ ?_ (sum_full_eq_zero f g hf hg hne)
    (fun i => f.norm_le_one _) (fun i => g.norm_le_one _) N
  · intro i
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · intro i
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]

end FiveCycle.PrimitivePair
end

/- Upstream section PrimitiveSupport. -/
section
namespace FiveCycle.PrimitiveSupport

theorem isPrimitive_iff_prime_kernel_witnesses {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) :
    χ.IsPrimitive ↔ ∀ p : ℕ, p.Prime → ∀ hp : p ∣ m,
      ∃ u : (ZMod m)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hp) u = 1 ∧ χ u ≠ 1 := by
  constructor
  · intro hPrim p hPrime hp
    have hd : m / p ∣ m := Nat.div_dvd_of_dvd hp
    by_contra hNoWitness
    have hFactor : χ.FactorsThrough (m / p) := by
      apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
      intro u hu
      have hVal : χ u = 1 := by
        by_contra hNontrivial
        exact hNoWitness ⟨u, MonoidHom.mem_ker.mp hu, hNontrivial⟩
      apply MonoidHom.mem_ker.mpr
      exact Units.ext (by simpa only [MulChar.coe_toUnitHom, Units.val_one] using hVal)
    have hCond : χ.conductor ∣ m / p :=
      (χ.mem_conductorSet_iff_conductor_dvd hd).mp hFactor
    rw [show χ.conductor = m from hPrim] at hCond
    have hDivPos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hp) hPrime.pos
    exact (Nat.not_le_of_lt (Nat.div_lt_self (NeZero.pos m) hPrime.one_lt))
      (Nat.le_of_dvd hDivPos hCond)
  · intro hWitness
    by_contra hNotPrimitive
    obtain ⟨c, hc⟩ := χ.conductor_dvd_level
    have hcOne : c ≠ 1 := by
      intro h
      apply hNotPrimitive
      change χ.conductor = m
      simpa only [h, mul_one] using hc.symm
    obtain ⟨p, hPrime, a, ha⟩ := Nat.exists_prime_and_dvd hcOne
    have hm : m = (χ.conductor * a) * p := by
      refine hc.trans ?_
      rw [ha]
      ac_rfl
    have hp : p ∣ m := ⟨χ.conductor * a, hm.trans (Nat.mul_comm _ _)⟩
    have hQuot : m / p = χ.conductor * a := by
      calc
        m / p = ((χ.conductor * a) * p) / p := congrArg (· / p) hm
        _ = χ.conductor * a := Nat.mul_div_cancel _ hPrime.pos
    have hd : m / p ∣ m := Nat.div_dvd_of_dvd hp
    have hFactor : χ.FactorsThrough (m / p) :=
      χ.factorsThrough_conductor.mono χ ⟨a, hQuot⟩ hd
    obtain ⟨u, hu, hNontrivial⟩ := hWitness p hPrime hp
    have hUnit : χ.toUnitHom u = 1 := MonoidHom.mem_ker.mp
      ((DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp hFactor
        (MonoidHom.mem_ker.mpr hu))
    apply hNontrivial
    simpa only [MulChar.coe_toUnitHom, Units.val_one] using
      congrArg (fun z : ℂˣ => (z : ℂ)) hUnit

theorem isPrimitive_of_prime_kernel_witnesses {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m)
    (h : ∀ p : ℕ, p.Prime → ∀ hp : p ∣ m,
      ∃ u : (ZMod m)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hp) u = 1 ∧ χ u ≠ 1) :
    χ.IsPrimitive :=
  (isPrimitive_iff_prime_kernel_witnesses χ).mpr h

end FiveCycle.PrimitiveSupport
end

/- Upstream section PrimitiveCrt. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.PrimitiveCrt

variable {S : Finset ℕ}

theorem mem_of_dvd (h : Primes S) {p : ℕ} (hp : p.Prime) (hd : p ∣ modulus S) :
    p ∈ S := by
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hp (h q hq)).mp hdiv).symm ▸ hq

theorem drop (h : Primes S) (p : S) (x : (ZMod p.val)ˣ)
    (hd : modulus S / p.val ∣ modulus S) :
    ZMod.unitsMap hd (includeAt h p.val x) = 1 := by
  have he : modulus S / p.val = modulus (S.erase p.val) := by
    have hh : modulus (S.erase p.val) * p.val = modulus S :=
      Finset.prod_erase_mul S (fun r => r) p.property
    exact (Nat.div_eq_of_eq_mul_left (h _ p.property).pos hh.symm)
  suffices hh : ∀ (T : Finset ℕ) (ht : Primes T) (hts : T ⊆ S) (hp : p.val ∉ T)
      (hd' : modulus T ∣ modulus S),
      ZMod.unitsMap hd' (includeAt h p.val x) = 1 by
    revert hd
    rw [he]
    exact hh _ (fun q hq => h q (Finset.mem_of_mem_erase hq))
      (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
  intro T ht hts hp hd'
  letI : NeZero (modulus S) := ⟨(Finset.prod_pos fun i hi => (h i hi).pos).ne'⟩
  let u := includeAt h p.val x
  let n := (u : ZMod (modulus S)).val
  have hn : (u : ZMod (modulus S)) = n := (ZMod.natCast_zmod_val _).symm
  have hn' : (ZMod.unitsMap hd' u : ZMod (modulus T)) = n := by
    rw [ZMod.unitsMap_val, hn, ZMod.cast_natCast hd']
  apply (split ht).injective
  rw [map_one]
  funext q
  apply Units.ext
  rw [split_nat ht _ n hn']
  have hnq : q.val ≠ p.val := fun hq => hp (hq ▸ q.property)
  have heq := split_nat h u n hn ⟨q.val, hts q.property⟩
  rw [show u = includeAt h p.val x from rfl, other h _ x _ hnq] at heq
  exact heq.symm

abbrev Word := ∀ p : ℕ, AddChar (Additive (ZMod p)ˣ) ℂ

noncomputable def value (h : Primes S) (z : Word) : (ZMod (modulus S))ˣ →* ℂ where
  toFun u := ∏ p : S, z p.val (Additive.ofMul (split h u p))
  map_one' := by simp
  map_mul' u v := by
    rw [map_mul, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    exact (z p.val).map_add_eq_mul (Additive.ofMul (split h u p)) (Additive.ofMul (split h v p))

noncomputable def character (h : Primes S) (z : Word) : DirichletCharacter ℂ (modulus S) :=
  MulChar.ofUnitHom (value h z).toHomUnits

theorem unit_value (h : Primes S) (z : Word) (u : (ZMod (modulus S))ˣ) :
    character h z u = ∏ p : S, z p.val (Additive.ofMul (split h u p)) := by
  change character h z u = value h z u
  simp [character]

theorem primitive (h : Primes S) (z : Word) (hz : ∀ p ∈ S, z p ≠ 1) :
    (character h z).IsPrimitive := by
  letI : NeZero (modulus S) :=
    ⟨(Finset.prod_pos fun i hi => (h i hi).pos).ne'⟩
  apply PrimitiveSupport.isPrimitive_of_prime_kernel_witnesses
  intro p hp hd
  have hm := mem_of_dvd h hp hd
  have hne : ∃ x : (ZMod p)ˣ, z p (Additive.ofMul x) ≠ 1 := by
    by_contra! hno
    exact hz p hm (DFunLike.ext _ _ fun x => hno x.toMul)
  obtain ⟨x,hx⟩ := hne
  refine ⟨includeAt h p x, drop h ⟨p,hm⟩ x _, ?_⟩
  rw [unit_value, Finset.prod_eq_single (⟨p,hm⟩ : S)]
  · rw [same h ⟨p,hm⟩ x]
    exact hx
  · intro q _ hq
    have hn : q.val ≠ p := fun e => hq (Subtype.ext e)
    rw [other h _ _ q hn]
    exact (z q.val).map_zero_eq_one
  · simp

end FiveCycle.PrimitiveCrt
end

/- Upstream section PrimitivePower. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PrimitiveCrt

namespace FiveCycle.PrimitivePower

variable {S : Finset ℕ}

theorem unit_of_coordinates (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ)
    (hu : ∀ p ∈ S, (u p : ZMod p) = n) :
    ∃ a : (ZMod (modulus S))ˣ, (a : ZMod (modulus S)) = n := by
  have hc : n.Coprime (modulus S) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply (ZMod.isUnit_iff_coprime _ _).mp
    exact ⟨u p,hu p hp⟩
  exact (ZMod.isUnit_iff_coprime _ _).mpr hc

theorem at_nat (h : Primes S) (z : Word) (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ)
    (hu : ∀ p ∈ S, (u p : ZMod p) = n) :
    character h z (n : ZMod (modulus S)) =
      ∏ p ∈ S, z p (Additive.ofMul (u p)) := by
  obtain ⟨a,ha⟩ := unit_of_coordinates n u hu
  rw [← ha, unit_value, ← Finset.prod_coe_sort S (fun p => z p (Additive.ofMul (u p)))]
  apply Finset.prod_congr rfl
  intro p _
  rw [show split h a p = u p.val from Units.ext
    ((split_nat h a n ha p).trans (hu p.val p.property).symm)]

noncomputable def active (S : Finset ℕ) (z : Word) (j : ℕ) : Finset ℕ :=
  S.filter fun p => (z p) ^ j ≠ 1

theorem exists_character (h : Primes S) (z : Word) (j : ℕ) :
    ∃ χ : DirichletCharacter ℂ (modulus (active S z j)), χ.IsPrimitive ∧
      ∀ (n : ℕ) (u : ∀ p : ℕ, (ZMod p)ˣ), (∀ p ∈ S, (u p : ZMod p) = n) →
        χ (n : ZMod (modulus (active S z j))) =
          (∏ p ∈ S, z p (Additive.ofMul (u p))) ^ j := by
  have sub : active S z j ⊆ S := Finset.filter_subset _ _
  have ht : Primes (active S z j) := fun p hp => h p (sub hp)
  let y : Word := fun p => (z p) ^ j
  refine ⟨character ht y, primitive ht y (fun _ hp => (Finset.mem_filter.mp hp).2), ?_⟩
  intro n u hu
  rw [at_nat ht y n u (fun p hp => hu p (sub hp)), ← Finset.prod_pow]
  simp_rw [← AddChar.pow_apply]
  apply Finset.prod_subset sub
  intro p hp hnot
  have he : z p ^ j = 1 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨hp,hn⟩)
  unfold y
  rw [he, AddChar.one_apply]

theorem transfer {ι : Type*} [Fintype ι] (h : Primes S) (z : Word) (j : ℕ)
    (b : ι → ℕ) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (hu : ∀ p ∈ S, ∀ i, (u p i : ZMod p) = b i)
    (t : ι → ℂ) {H : ℝ}
    (hlarge : H ≤ ‖∑ i, (t i * ∏ p ∈ S, z p (Additive.ofMul (u p i))) ^ j‖) :
    ∃ χ : DirichletCharacter ℂ (modulus (active S z j)), χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i ^ j * χ (b i : ZMod (modulus (active S z j)))‖ := by
  obtain ⟨χ,hχ,he⟩ := exists_character h z j
  refine ⟨χ,hχ,?_⟩
  have eq (i : ι) := he (b i) (fun p => u p i) (fun p hp => hu p hp i)
  simp_rw [eq, ← mul_pow]
  exact hlarge

end FiveCycle.PrimitivePower
end

/- Upstream section MasterBernoulli. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterBernoulli

open JointBernoulli
variable {ι : Type*}

noncomputable def expectation (S : Finset ι) (p : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, bernoulliWeight S p A * f A

theorem expectation_insert {x : ι} {S : Finset ι} (hx : x ∉ S) (p : ι → ℝ) (f : Finset ι → ℝ) :
    expectation (insert x S) p f = (1-p x) * expectation S p f + p x * expectation S p (fun A => f (insert x A)) := by
  unfold expectation
  rw [Finset.sum_powerset_insert hx, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A hA => ?_
    have ha := Finset.notMem_mono (Finset.mem_powerset.mp hA) hx
    have hs : insert x S \ A = insert x (S \ A) := by
      ext y
      by_cases hy : y = x <;> simp [hy, ha]
    rw [bernoulliWeight, hs, Finset.prod_insert (by simp [hx]), bernoulliWeight]
    ring
  · refine Finset.sum_congr rfl fun A hA => ?_
    have ha := Finset.notMem_mono (Finset.mem_powerset.mp hA) hx
    have hs : insert x S \ insert x A = S \ A := by
      ext y
      by_cases hy : y = x <;> simp [hy, hx]
    rw [bernoulliWeight, hs, Finset.prod_insert ha, bernoulliWeight]
    ring

private theorem expectation_combo (S : Finset ι) (p : ι → ℝ) (u v : ℝ) (f g : Finset ι → ℝ) :
    expectation S p (fun A => u * f A + v * g A) = u * expectation S p f + v * expectation S p g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem thin (S : Finset ι) (p q : ι → ℝ) (f : Finset ι → ℝ) :
    expectation S p (fun A => expectation A q f) =
    expectation S (fun i => p i * q i) f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [expectation, bernoulliWeight]
  | @insert x S hx ih =>
    rw [expectation_insert hx, expectation_insert hx, ih]
    have he : expectation S p (fun A => expectation (insert x A) q f) =
        expectation S p (fun A => (1-q x) * expectation A q f +
          q x * expectation A q (fun J => f (insert x J))) := by
      unfold expectation
      refine Finset.sum_congr rfl fun A hA => ?_
      exact congrArg (fun z => bernoulliWeight S p A * z)
        (expectation_insert (Finset.notMem_mono (Finset.mem_powerset.mp hA) hx) q f)
    rw [he, expectation_combo, ih, ih]
    ring

theorem total (S : Finset ι) (p : ι → ℝ) :
    (∑ A ∈ S.powerset, bernoulliWeight S p A) = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add]
  simp

theorem positive {S : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (A : Finset ι) (hA : A ∈ S.powerset) :
    0 ≤ bernoulliWeight S p A :=
  mul_nonneg (Finset.prod_nonneg (fun i hi => (hp i (Finset.mem_powerset.mp hA hi)).1))
    (Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2))

theorem mean_card (S : Finset ι) (p : ι → ℝ) :
    expectation S p (fun A => (A.card : ℝ)) = ∑ i ∈ S, p i := by
  induction S using Finset.induction_on with
  | empty => simp [expectation]
  | @insert x S hx ih =>
    rw [expectation_insert hx, ih, Finset.sum_insert hx]
    have he : expectation S p (fun A => ((insert x A).card : ℝ)) =
        expectation S p (fun A => (A.card : ℝ)) + 1 := by
      unfold expectation
      rw [← total S p, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hA => ?_
      dsimp only
      rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp hA) hx),
        Nat.cast_succ, mul_add, mul_one]
    rw [he, ih]
    ring

end FiveCycle.MasterBernoulli
end

/- Upstream section TestOverlap. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TestOverlap

open JointBernoulli

variable {β : Type*}

theorem fixed_overlap_le (M a : Finset β) (ha : a ⊆ M) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) {δ : ℝ}
    (hpδ : ∀ i ∈ M, p i ≤ δ) (l : ℕ) :
    (∑ b ∈ M.powerset, bernoulliWeight M p b * (if l ≤ (a ∩ b).card then 1 else 0)) ≤
      (a.card.choose l : ℝ) * δ ^ l := by
  let S := a.powersetCard l
  let I (b U : Finset β) : ℝ := if U ⊆ b then bernoulliWeight M p b else 0
  have hI (b : Finset β) (hb : b ∈ M.powerset) (U : Finset β) : 0 ≤ I b U :=
    ite_nonneg (MasterBernoulli.positive hp b hb) le_rfl
  have hCover (b : Finset β) (hb : b ∈ M.powerset) :
      bernoulliWeight M p b * (if l ≤ (a ∩ b).card then 1 else 0) ≤ ∑ U ∈ S, I b U := by
    by_cases h : l ≤ (a ∩ b).card
    · obtain ⟨U, hU, hSize⟩ := Finset.exists_subset_card_eq h
      have hUA : U ⊆ a := hU.trans Finset.inter_subset_left
      have hUB : U ⊆ b := hU.trans Finset.inter_subset_right
      have hUS : U ∈ S := Finset.mem_powersetCard.mpr ⟨hUA, hSize⟩
      calc
        _ = I b U := by simp [I, h, hUB]
        _ ≤ _ := Finset.single_le_sum (fun V _ => hI b hb V) hUS
    · rw [if_neg h, mul_zero]
      exact Finset.sum_nonneg fun U _ => hI b hb U
  have hOne (U : Finset β) (hU : U ∈ S) : (∑ b ∈ M.powerset, I b U) ≤ δ ^ l := by
    obtain ⟨hUA, hCard⟩ := Finset.mem_powersetCard.mp hU
    have hUM : U ⊆ M := hUA.trans ha
    unfold I
    rw [← Finset.sum_filter, MasterThinning.sum_containing_eq_prod M U p hUM, ← hCard,
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i hi => (hp i (hUM hi)).1) (fun i hi => hpδ i (hUM hi))
  calc
    _ ≤ ∑ b ∈ M.powerset, ∑ U ∈ S, I b U := Finset.sum_le_sum hCover
    _ = ∑ U ∈ S, ∑ b ∈ M.powerset, I b U := Finset.sum_comm
    _ ≤ ∑ _U ∈ S, δ ^ l := Finset.sum_le_sum hOne
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]

theorem overlap_le (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpδ : ∀ i ∈ M, p i ≤ δ) (k l : ℕ) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a * bernoulliWeight M p b *
      (if a.card ≤ k ∧ l ≤ (a ∩ b).card then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ k * δ ^ l := by
  have hFirst (a : Finset β) (ha : a ∈ M.powerset) :
      (∑ b ∈ M.powerset, bernoulliWeight M p b *
        (if a.card ≤ k ∧ l ≤ (a ∩ b).card then (1 : ℝ) else 0)) ≤
        (2 : ℝ) ^ k * δ ^ l := by
    by_cases hCard : a.card ≤ k
    · have hChoose : a.card.choose l ≤ 2 ^ a.card := by
        rw [← Finset.card_powersetCard l a, ← Finset.card_powerset a]
        exact Finset.card_le_card fun U hU =>
          Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
      have hCount : (a.card.choose l : ℝ) ≤ (2 : ℝ) ^ a.card := by exact_mod_cast hChoose
      simp only [hCard, true_and]
      exact (fixed_overlap_le M a (Finset.mem_powerset.mp ha) p hp hpδ l).trans
        (mul_le_mul_of_nonneg_right
          (hCount.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hCard)) (pow_nonneg hδ _))
    · simp [hCard, mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k) (pow_nonneg hδ l)]
  calc
    _ = ∑ a ∈ M.powerset, bernoulliWeight M p a * ∑ b ∈ M.powerset,
        bernoulliWeight M p b * (if a.card ≤ k ∧ l ≤ (a ∩ b).card then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ a ∈ M.powerset, bernoulliWeight M p a * ((2 : ℝ) ^ k * δ ^ l) :=
      Finset.sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (hFirst a ha) (MasterBernoulli.positive hp a ha)
    _ = _ := by rw [← Finset.sum_mul, MasterBernoulli.total, one_mul]

end FiveCycle.TestOverlap
end

/- Upstream section ConductorGram. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.ConductorGram

variable {α β : Type*}

private theorem gram (S : Finset α) (T : Finset β) (f : α → β → ℂ) (c : α → ℂ) :
    (↑(∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, c a * conj (c b) * ∑ i ∈ T, f a i * conj (f b i) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem energy_le (S : Finset α) (T : Finset β) (f : α → β → ℂ) (c : α → ℂ)
    {D : ℝ} (hD : 0 ≤ D) (hc : ∀ a ∈ S, ‖c a‖ ≤ 1)
    (hf : ∀ a ∈ S, ∀ i ∈ T, ‖f a i‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ‖∑ i ∈ T, f a i * conj (f b i)‖ ≤ D) :
    (∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2) ≤
      (S.card : ℝ) * (T.card + S.card * D) := by
  have c1 (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u * conj v‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    simpa only [one_mul] using mul_le_mul hu hv (norm_nonneg _) zero_le_one
  have hnon : 0 ≤ ∑ i ∈ T, ‖∑ a ∈ S, c a * f a i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hnon, ← Complex.norm_real, gram]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ S, ((if b = a then (T.card : ℝ) else 0) + D) := by
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (c1 _ _ (hc a ha) (hc b hb))).trans ?_
      by_cases h : a = b
      · subst b
        rw [if_pos rfl]
        refine le_add_of_le_of_nonneg ?_ hD
        refine (norm_sum_le _ _).trans ?_
        simpa using Finset.sum_le_sum (s := T)
          (fun i hi => c1 _ _ (hf a ha i hi) (hf a ha i hi))
      · rw [if_neg (Ne.symm h), zero_add]
        exact hpair a ha b hb h
    _ = _ := by simp [Finset.sum_add_distrib, ha]

end FiveCycle.ConductorGram
end

/- Upstream section ConductorMoment. -/
section
open scoped BigOperators Classical ComplexConjugate
open FiveCycle.MasterDiagonal

namespace FiveCycle.ConductorMoment

variable {α ι : Type*} [Fintype ι]

theorem tuple_sum_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x) (j : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ u : Fin j → ι, w (integerTupleProduct b u)) ≤
      (j.factorial : ℝ) * ∑ n ∈ Finset.range (x ^ j + 1), w n := by
  let U := (Finset.univ : Finset (Fin j → ι))
  let p : (Fin j → ι) → ℕ := integerTupleProduct b
  have maps (u) (_ : u ∈ U) : p u ∈ Finset.range (x ^ j + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∏ _k : Fin j, x := Finset.prod_le_prod' (fun k _ => hx (u k))
      _ = _ := by simp
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun u => w (p u)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  let V := U.filter (fun u => p u = n)
  have size : V.card ≤ j.factorial := by
    rcases V.eq_empty_or_nonempty with hv | ⟨u, hu⟩
    · simp [hv]
    refine le_trans (Finset.card_le_card ?_) (card_diagonalFiber_le_factorial b hinj hp u)
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm⟩
  calc
    _ = ∑ _u ∈ V, w n :=
      Finset.sum_congr rfl fun _ h => congrArg w (Finset.mem_filter.mp h).2
    _ = (V.card : ℝ) * w n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (hw _)

private theorem cauchy {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i, g i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, g i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) g

private theorem phase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ h⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem amplify (b : ι → ℕ) (S : Finset α) (f : α → ℕ →* ℂ)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖) :
    ∃ c : α → ℂ, (∀ a, ‖c a‖ ≤ 1) ∧
      ((S.card : ℝ) * H ^ j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ j *
        ∑ u : Fin j → ι, ‖∑ a ∈ S, c a * f a (integerTupleProduct b u)‖ ^ 2 := by
  let z (a : α) := (∑ i, t i * f a (b i)) ^ j
  let w (u : Fin j → ι) := ∏ k, t (u k)
  choose c hc he using fun a => phase (z a)
  refine ⟨c, hc, ?_⟩
  let g (u : Fin j → ι) := ∑ a ∈ S, c a * f a (integerTupleProduct b u)
  have expand (a : α) :
      z a = ∑ u : Fin j → ι, w u * f a (integerTupleProduct b u) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, w, integerTupleProduct, map_prod] using
      Fintype.prod_sum (fun (_ : Fin j) i => t i * f a (b i))
  have eq : (↑(∑ a ∈ S, ‖z a‖) : ℂ) = ∑ u, w u * g u := by
    rw [Complex.ofReal_sum]
    simp_rw [← he, expand, g, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h : (S.card : ℝ) * H ^ j ≤ ∑ u, ‖g u‖ := by
    calc
      _ ≤ ∑ a ∈ S, ‖z a‖ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro a ha
        unfold z
        rw [norm_pow]
        exact pow_le_pow_left₀ hH (hlarge a ha) _
      _ = ‖∑ u, w u * g u‖ := by
        rw [← eq, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      _ ≤ ∑ u, ‖w u * g u‖ := norm_sum_le _ _
      _ = _ := by simp [w, norm_prod, ht]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using cauchy (fun u => ‖g u‖)

theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset α) (f : α → ℕ →* ℂ) (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1)
    (j : ℕ) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hlarge : ∀ a ∈ S, H ≤ ‖∑ i, t i * f a (b i)‖)
    (hf : ∀ a ∈ S, ∀ n : ℕ, ‖f a n‖ ≤ 1)
    (hpair : ∀ a ∈ S, ∀ d ∈ S, a ≠ d →
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ D) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤
      (Fintype.card ι : ℝ) ^ j * j.factorial * (↑(x ^ j + 1 : ℕ) + S.card * D) := by
  obtain ⟨c, hc, h⟩ := amplify b S f t ht j hH hlarge
  have he := ConductorGram.energy_le S (Finset.range (x ^ j + 1)) (fun a n => f a n)
    c hD (fun a _ => hc a) (fun a ha n _ => hf a ha n) hpair
  rw [Finset.card_range] at he
  have hu := tuple_sum_le b hinj hp hx j
    (fun n => ‖∑ a ∈ S, c a * f a n‖ ^ 2) (fun _ => sq_nonneg _)
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ((S.card : ℝ) * H ^ j) ^ 2 := by ring
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg j.factorial)) (by positivity)
    _ = _ := by ring

end FiveCycle.ConductorMoment
end

/- Upstream section ConductorLarge. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.ConductorLarge

variable {ι : Type*} [Fintype ι]

theorem count_le (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {F : ℝ} (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      H ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) * (H ^ j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ j * j.factorial *
      (↑(x ^ j + 1 : ℕ) + S.card * (4 * F ^ 2)) := by
  choose χ hprim hχ using fun a : S => hlarge a.val a.property
  let f (a : S) : ℕ →* ℂ :=
    { toFun := fun n => χ a (n : ZMod a.val)
      map_one' := by simp
      map_mul' := by intros; rw [Nat.cast_mul, map_mul] }
  have nz (a : S) : NeZero a.val := ⟨(hS _ a.property).1.ne'⟩
  have hn (a : S) (_ : a ∈ Finset.univ) (n : ℕ) : ‖f a n‖ ≤ 1 := by
    letI := nz a
    exact (χ a).norm_le_one _
  have pairs (a : S) (_ : a ∈ Finset.univ) (d : S) (_ : d ∈ Finset.univ) (had : a ≠ d) :
      ‖∑ n ∈ Finset.range (x ^ j + 1), f a n * conj (f d n)‖ ≤ 4 * F ^ 2 := by
    letI := nz a
    letI := nz d
    refine (PrimitivePair.partial_le (χ a) (χ d) (hprim a) (hprim d)
      (fun he => had (Subtype.ext he)) _).trans ?_
    rw [Nat.cast_mul]
    have ha := (hS a a.property).2
    have hd := (hS d d.property).2
    exact (mul_le_mul ha hd (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)).trans
      (by apply le_of_eq; ring)
  simpa only [Finset.card_univ, Fintype.card_coe] using
    ConductorMoment.count_le b hinj hp hx Finset.univ f t ht j hH
      (by positivity : 0 ≤ 4 * F ^ 2) (fun a _ => hχ a) hn pairs

private theorem absorb {n A D X B : ℝ} (hn : 0 ≤ n)
    (h : n ≤ A * (X + n * D)) (hd : 2 * A * D ≤ 1) (hx : 2 * A * X ≤ B) :
    n ≤ B := by
  have hh := mul_le_mul_of_nonneg_left hd hn
  linarith

theorem dyadic [Nonempty ι] (b : ι → ℕ) (hinj : Function.Injective b)
    (hp : ∀ i, (b i).Prime) {x : ℕ} (hx : ∀ i, b i ≤ x)
    (S : Finset ℕ) {F : ℝ} (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) (j : ℕ) {J B : ℝ} (hJ : 0 < J)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖)
    (hD : 2 * (J ^ (4 * j) * j.factorial / (Fintype.card ι : ℝ) ^ j) * (4 * F ^ 2) ≤ 1)
    (hX : 2 * (J ^ (4 * j) * j.factorial / (Fintype.card ι : ℝ) ^ j) *
      ↑(x ^ j + 1 : ℕ) ≤ B) :
    (S.card : ℝ) ≤ B := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := count_le b hinj hp hx S hS t ht j
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) / J ^ 2) hlarge
  refine absorb (Nat.cast_nonneg _) ?_ hD hX
  have he : J ^ (4 * j) = ((J ^ 2) ^ j) ^ 2 := by
    rw [← pow_mul, ← pow_mul, show 2 * (j * 2) = 4 * j by omega]
  rw [he]
  rw [div_pow, div_pow] at h
  field_simp at h ⊢
  linarith

end FiveCycle.ConductorLarge
end

/- Upstream section ConductorScale. -/
section
open scoped BigOperators Classical
open Real

namespace FiveCycle.ConductorScale

theorem bounds {x j : ℕ} {N J F : ℝ} (hx : 1 ≤ x) (hj : 0 < j) (hN : 0 < N)
    (hJ : 0 < J) (hF : 1 ≤ F)
    (hscale : 100 * log 2 ≤ log F / 3)
    (hpop : 93 * log x ≤ 100 * log N)
    (hjmax : 200 * log j ≤ log x)
    (hJmax : 1000 * log J ≤ log x)
    (hlo : 23 * log F ≤ 10 * j * log x)
    (hhi : 100 * j * log x ≤ 231 * log F) :
    2 * (J ^ (4 * j) * j.factorial / N ^ j) * (4 * F ^ 2) ≤ 1 ∧
    2 * (J ^ (4 * j) * j.factorial / N ^ j) * ↑(x ^ j + 1 : ℕ) ≤
      F ^ (21 / 100 : ℝ) := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hF' : 0 < F := zero_lt_one.trans_le hF
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have hlf : log j.factorial ≤ (j : ℝ) * log j := by
    rw [← log_pow]
    exact log_le_log hfac (by exact_mod_cast j.factorial_le_pow)
  let A := J ^ (4 * j) * j.factorial / N ^ j
  have ha : 0 < A := by unfold A; positivity
  have hlog : 100 * log A ≤ -211 * log F := by
    have h1 := mul_le_mul_of_nonneg_left hpop hj'.le
    have h2 := mul_le_mul_of_nonneg_left hjmax hj'.le
    have h3 := mul_le_mul_of_nonneg_left hJmax hj'.le
    unfold A
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hfac.ne',
      log_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1,h2,h3,hlf,hlo,log_nonneg hF]
  have hx0 := zero_lt_one.trans_le hx'
  change 2 * A * (4 * F ^ 2) ≤ 1 ∧ 2 * A * _ ≤ _
  constructor
  · apply (log_le_log_iff (by positivity) zero_lt_one).mp
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by positivity) (by positivity),
      log_mul (by positivity) ha.ne', log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_one, Nat.cast_ofNat]
    linarith only [hlog, hscale, log_nonneg hF]
  · have hh : (↑(x ^ j + 1 : ℕ) : ℝ) ≤ 2 * (x : ℝ) ^ j := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, two_mul]
      exact add_le_add le_rfl (one_le_pow₀ hx')
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * A)).trans ?_
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) ha.ne',
      log_mul (by positivity) (by positivity), log_pow, log_rpow hF']
    linarith only [hlog, hhi, hscale, log_nonneg hF]

theorem card_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : ι → ℕ) (hinj : Function.Injective b) (hp : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (S : Finset ℕ) {F : ℝ}
    (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ 2 * F)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) {j : ℕ} {J : ℝ}
    (hj : 0 < j) (hJ : 0 < J) (hF : 1 ≤ F)
    (hscale : 100 * log 2 ≤ log F / 3)
    (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hjmax : 200 * log j ≤ log x)
    (hJmax : 1000 * log J ≤ log x)
    (hlo : 23 * log F ≤ 10 * j * log x)
    (hhi : 100 * j * log x ≤ 231 * log F)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (S.card : ℝ) ≤ F ^ (21 / 100 : ℝ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hx' := (hp i).pos.trans_le (hx i)
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨hD,hX⟩ := bounds hx' hj hN hJ hF hscale hpop hjmax hJmax hlo hhi
  exact ConductorLarge.dyadic b hinj hp hx S hS t ht j hJ hlarge hD hX

end FiveCycle.ConductorScale
end

/- Upstream section TestUnion. -/
section
open scoped BigOperators Classical
open FiveCycle.JointBernoulli FiveCycle.MasterBernoulli

namespace FiveCycle.TestUnion

variable {β : Type*}

private theorem combo (S : Finset β) (p : β → ℝ) (u v : ℝ) (f g : Finset β → ℝ) :
    expectation S p (fun A => u * f A + v * g A) =
      u * expectation S p f + v * expectation S p g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem union (M : Finset β) (p q : β → ℝ) (f : Finset β → ℝ) :
    expectation M p (fun a => expectation M q (fun b => f (a ∪ b))) =
      expectation M (fun i => 1 - (1 - p i) * (1 - q i)) f := by
  induction M using Finset.induction_on generalizing f with
  | empty => simp [expectation, bernoulliWeight]
  | @insert x S hx ih =>
    have h₁ (A B : Finset β) : insert x A ∪ B = insert x (A ∪ B) := by
      ext; simp
    have h₂ (A B : Finset β) : A ∪ insert x B = insert x (A ∪ B) := by
      ext; simp
    simp only [expectation_insert hx, h₁, h₂, Finset.insert_idem, combo]
    rw [ih f, ih (fun A => f (insert x A))]
    ring

theorem contains (M U : Finset β) (p : β → ℝ) (hu : U ⊆ M) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if U ⊆ a ∪ b then (1 : ℝ) else 0)) =
      ∏ i ∈ U, (1 - (1 - p i) * (1 - p i)) := by
  have he := union M p p (fun c => if U ⊆ c then (1 : ℝ) else 0)
  rw [← MasterThinning.sum_containing_eq_prod M U _ hu]
  simpa only [expectation, Finset.mul_sum, mul_assoc, Finset.sum_filter, mul_ite, mul_one,
    mul_zero] using he

theorem family {α : Type*} (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (S : Finset α) (U : α → Finset β)
    (hu : ∀ d ∈ S, U d ⊆ M) {C : ℝ}
    (hc : ∀ d ∈ S, (∏ i ∈ U d, (2 * p i)) ≤ C) :
    (∑ a ∈ M.powerset, ∑ b ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p b * (if ∃ d ∈ S, U d ⊆ a ∪ b then (1 : ℝ) else 0)) ≤
      S.card * C := by
  let w := bernoulliWeight M p
  let I (a b : Finset β) (d : α) : ℝ := if U d ⊆ a ∪ b then 1 else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, ∑ d ∈ S, w a * w b * I a b d := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (positive hp a ha) (positive hp b hb))
      have nn (d) (_ : d ∈ S) : 0 ≤ I a b d := by unfold I; split <;> simp
      split
      · next h =>
          obtain ⟨d,hd,hsub⟩ := h
          simpa [I,hsub] using Finset.single_le_sum nn hd
      · exact Finset.sum_nonneg nn
    _ = ∑ d ∈ S, ∑ a ∈ M.powerset, ∑ b ∈ M.powerset, w a * w b * I a b d := by
      rw [Finset.sum_comm (s := S)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro d hd
      unfold I w
      rw [contains M _ p (hu d hd)]
      refine le_trans ?_ (hc d hd)
      apply Finset.prod_le_prod₀
      · intro i hi
        obtain ⟨hl,hr⟩ := hp i (hu d hd hi)
        nlinarith
      · intro i _
        nlinarith [sq_nonneg (p i)]

end FiveCycle.TestUnion
end

/- Upstream section TestBand. -/
section
open scoped BigOperators Classical
open FiveCycle.JointBernoulli Real

namespace FiveCycle.TestBand

variable {ι β : Type*} [Fintype ι] [Nonempty ι]

theorem rare (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hp' : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (S : Finset ℕ) {F : ℝ}
    (hS : ∀ m ∈ S, F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * F)
    (U : ℕ → Finset β) (hu : ∀ m ∈ S, U m ⊆ M)
    (hprod : ∀ m ∈ S, (∏ i ∈ U m, r i) = m)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) {j : ℕ} {J : ℝ}
    (hj : 0 < j) (hJ : 0 < J) (hF : 1 ≤ F)
    (hscale : 100 * log 2 ≤ log F / 3)
    (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hjmax : 200 * log j ≤ log x)
    (hJmax : 1000 * log J ≤ log x)
    (hlo : 23 * log F ≤ 10 * j * log x)
    (hhi : 100 * j * log x ≤ 231 * log F)
    (hlarge : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
      (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖) :
    (∑ a ∈ M.powerset, ∑ d ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p d * (if ∃ m ∈ S, U m ⊆ a ∪ d then (1 : ℝ) else 0)) ≤
        F ^ (-68 / 100 : ℝ) := by
  have hf : 0 < F := zero_lt_one.trans_le hF
  have hc (m) (hm : m ∈ S) : (∏ i ∈ U m, (2 * p i)) ≤ F ^ (-89 / 100 : ℝ) := by
    calc
      _ ≤ ∏ i ∈ U m, (r i : ℝ) ^ (-89 / 100 : ℝ) :=
        Finset.prod_le_prod₀ (fun i hi => mul_nonneg (by norm_num) (hp i (hu m hm hi)).1)
          (fun i hi => hsmall i (hu m hm hi))
      _ = (m : ℝ) ^ (-89 / 100 : ℝ) := by
        rw [Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg (r i)), ← Nat.cast_prod, hprod m hm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hf (hS m hm).1 (by norm_num)
  have hc' (m) (hm : m ∈ S) : 0 < m ∧ (m : ℝ) ≤ 2 * F :=
    ⟨by exact_mod_cast hf.trans_le (hS m hm).1, (hS m hm).2⟩
  have bound := ConductorScale.card_le b hinj hp' hx S hc' t ht hj hJ hF
    hscale hpop hjmax hJmax hlo hhi hlarge
  refine (TestUnion.family M p hp S U hu hc).trans ?_
  refine (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hf.le _)).trans ?_
  rw [← Real.rpow_add hf]
  norm_num

end FiveCycle.TestBand
end

/- Upstream section TestBands. -/
section
open scoped BigOperators Classical
open FiveCycle.JointBernoulli Real

namespace FiveCycle.TestBands

variable {ι β δ : Type*} [Fintype ι]

structure Band (M : Finset β) (U : ℕ → Finset β) (r : β → ℕ)
    (b : ι → ℕ) (x : ℕ) (J : ℝ) where
  F : ℝ
  S : Finset ℕ
  j : ℕ
  t : ι → ℂ
  mem_interval : ∀ m ∈ S, F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * F
  support_subset : ∀ m ∈ S, U m ⊆ M
  support_product : ∀ m ∈ S, (∏ i ∈ U m, r i) = m
  twist_norm : ∀ i, ‖t i‖ = 1
  moment_pos : 0 < j
  scale_one_le : 1 ≤ F
  scale_log_lower : 100 * log 2 ≤ log F / 3
  moment_log_upper : 200 * log j ≤ log x
  scale_comparison_lower : 23 * log F ≤ 10 * j * log x
  scale_comparison_upper : 100 * j * log x ≤ 231 * log F
  large_mean : ∀ m ∈ S, ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧
    (Fintype.card ι : ℝ) / J ^ 2 ≤ ‖∑ i, t i * χ (b i : ZMod m)‖

variable [Nonempty ι]

theorem rare_sum (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (U : ℕ → Finset β) {J : ℝ}
    (hJ : 0 < J) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hJmax : 1000 * log J ≤ log x) (D : Finset δ)
    (bands : δ → Band M U r b x J) (bad : Finset β → Finset β → Prop)
    (hcover : ∀ a ∈ M.powerset, ∀ c ∈ M.powerset, bad a c →
      ∃ d ∈ D, ∃ m ∈ (bands d).S, U m ⊆ a ∪ c) :
    (∑ a ∈ M.powerset, ∑ c ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p c * (if bad a c then (1 : ℝ) else 0)) ≤
      ∑ d ∈ D, (bands d).F ^ (-68 / 100 : ℝ) := by
  let w := bernoulliWeight M p
  let I (a c : Finset β) (d : δ) : ℝ :=
    if ∃ m ∈ (bands d).S, U m ⊆ a ∪ c then 1 else 0
  calc
    _ ≤ ∑ a ∈ M.powerset, ∑ c ∈ M.powerset, ∑ d ∈ D, w a * w c * I a c d := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro c hc
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (MasterBernoulli.positive hp a ha) (MasterBernoulli.positive hp c hc))
      have hn (d : δ) (_ : d ∈ D) : 0 ≤ I a c d := by
        unfold I
        split <;> simp
      split
      · next h =>
          obtain ⟨d, hd, hm⟩ := hcover a ha c hc h
          simpa only [I, if_pos hm] using Finset.single_le_sum hn hd
      · exact Finset.sum_nonneg hn
    _ = ∑ d ∈ D, ∑ a ∈ M.powerset, ∑ c ∈ M.powerset, w a * w c * I a c d := by
      rw [Finset.sum_comm (s := D)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      let band := bands d
      exact TestBand.rare M p hp r hsmall b hinj hprime hx band.S band.mem_interval U
        band.support_subset band.support_product band.t band.twist_norm band.moment_pos hJ
        band.scale_one_le band.scale_log_lower hpop band.moment_log_upper hJmax
        band.scale_comparison_lower band.scale_comparison_upper band.large_mean

theorem rare (M : Finset β) (p : β → ℝ)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) (r : β → ℕ)
    (hsmall : ∀ i ∈ M, 2 * p i ≤ (r i : ℝ) ^ (-89 / 100 : ℝ))
    (b : ι → ℕ) (hinj : Function.Injective b) (hprime : ∀ i, (b i).Prime)
    {x : ℕ} (hx : ∀ i, b i ≤ x) (U : ℕ → Finset β) {J : ℝ}
    (hJ : 0 < J) (hpop : 93 * log x ≤ 100 * log (Fintype.card ι))
    (hJmax : 1000 * log J ≤ log x) (D : Finset δ)
    (bands : δ → Band M U r b x J) {F₀ : ℝ}
    (hF₀ : 0 < F₀) (hscale : ∀ d ∈ D, F₀ ≤ (bands d).F)
    (bad : Finset β → Finset β → Prop)
    (hcover : ∀ a ∈ M.powerset, ∀ c ∈ M.powerset, bad a c →
      ∃ d ∈ D, ∃ m ∈ (bands d).S, U m ⊆ a ∪ c) :
    (∑ a ∈ M.powerset, ∑ c ∈ M.powerset, bernoulliWeight M p a *
      bernoulliWeight M p c * (if bad a c then (1 : ℝ) else 0)) ≤
      D.card * F₀ ^ (-68 / 100 : ℝ) := by
  refine (rare_sum M p hp r hsmall b hinj hprime hx U hJ hpop hJmax D bands bad hcover).trans ?_
  calc
    _ ≤ ∑ _d ∈ D, F₀ ^ (-68 / 100 : ℝ) :=
      Finset.sum_le_sum fun d hd =>
        Real.rpow_le_rpow_of_nonpos hF₀ (hscale d hd) (by norm_num)
    _ = _ := by simp

end FiveCycle.TestBands
end

/- Upstream section TestSpectrum. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PrimitiveCrt FiveCycle.PrimitivePower
open FiveCycle.TestBands Real

namespace FiveCycle.TestSpectrum

variable {ι β : Type*} [Fintype ι]

structure Labels (M : Finset β) where
  S : Finset ℕ
  prime : Primes S
  tag : ℕ → β
  r : β → ℕ
  left : Function.LeftInverse r tag
  mem : ∀ p ∈ S, tag p ∈ M

variable {M : Finset β}

noncomputable def support (l : Labels M) (m : ℕ) := m.primeFactors.image l.tag

theorem support_eq (l : Labels M) (T : Finset ℕ) (ht : T ⊆ l.S) :
    support l (modulus T) = T.image l.tag := by
  have he : (modulus T).primeFactors = T := Nat.primeFactors_prod fun p hp => l.prime p (ht hp)
  rw [support, he]

structure Window (x : ℕ) where
  F : ℝ
  j : ℕ
  pos : 0 < j
  one : 1 ≤ F
  lower : 100 * log 2 ≤ log F / 3
  max : 200 * log j ≤ log x
  lo : 23 * log F ≤ 10 * j * log x
  hi : 100 * j * log x ≤ 231 * log F

variable {x : ℕ}

noncomputable def spectrum (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) : Finset ℕ :=
  (l.S.powerset.image modulus).filter fun m =>
    (v.F ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * v.F) ∧
    ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧ (Fintype.card ι : ℝ) / J ^ 2 ≤
      ‖∑ i, t i * χ (b i : ZMod m)‖

noncomputable def band (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) (ht : ∀ i, ‖t i‖ = 1) : Band M (support l) l.r b x J where
  F := v.F
  S := spectrum l b J v t
  j := v.j
  t := t
  mem_interval := fun _ h => (Finset.mem_filter.mp h).2.1
  support_subset := by
    intro m hm
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    rw [support_eq l T (Finset.mem_powerset.mp hT)]
    exact Finset.image_subset_iff.mpr fun p hp => l.mem p (Finset.mem_powerset.mp hT hp)
  support_product := by
    intro m hm
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    rw [support_eq l T (Finset.mem_powerset.mp hT), Finset.prod_image l.left.injective.injOn]
    exact Finset.prod_congr rfl fun p _ => l.left p
  twist_norm := ht
  moment_pos := v.pos
  scale_one_le := v.one
  scale_log_lower := v.lower
  moment_log_upper := v.max
  scale_comparison_lower := v.lo
  scale_comparison_upper := v.hi
  large_mean := fun _ h => (Finset.mem_filter.mp h).2.2

theorem covered (l : Labels M) (b : ι → ℕ) (J : ℝ) (v : Window x)
    (t : ι → ℂ) (z : Word) (j : ℕ) (u : ∀ p : ℕ, ι → (ZMod p)ˣ)
    (hu : ∀ p ∈ l.S, ∀ i, (u p i : ZMod p) = b i)
    (hv : v.F ≤ (modulus (active l.S z j) : ℝ) ∧ (modulus (active l.S z j) : ℝ) ≤ 2 * v.F)
    (hlarge : (Fintype.card ι : ℝ) / J ^ 2 ≤
      ‖∑ i, (t i * ∏ p ∈ l.S, z p (Additive.ofMul (u p i))) ^ j‖) :
    modulus (active l.S z j) ∈ spectrum l b J v (fun i => t i ^ j) := by
  refine Finset.mem_filter.mpr ⟨?_, hv, transfer l.prime z j b u hu t hlarge⟩
  exact Finset.mem_image.mpr ⟨active l.S z j,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _),rfl⟩

end FiveCycle.TestSpectrum
end

/- Upstream section TestWindow. -/
section
open Real

namespace FiveCycle.TestWindow

noncomputable def of_scale {x : ℕ} (hx : 1 < x) (F : ℝ)
    (hF : 1 ≤ F) (hlower : 100 * log 2 ≤ log F / 3)
    (hsep : 100 * log x ≤ log F)
    (hcap : 23 * log F / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ)) :
    TestSpectrum.Window x := by
  let L : ℝ := 23 * log F / (10 * log x)
  let j : ℕ := ⌈L⌉₊
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hlogx : 0 < log x := Real.log_pos hx'
  have hDen : 0 < 10 * log x := by positivity
  have hlogF : 0 < log F := by linarith only [hlogx, hsep]
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hj : 0 < j := Nat.ceil_pos.mpr hL
  have hjLower : L ≤ (j : ℝ) := Nat.le_ceil L
  have hjUpper : (j : ℝ) < L + 1 := Nat.ceil_lt_add_one hL.le
  refine ⟨F, j, hj, hF, hlower, ?_, ?_, ?_⟩
  · have hjReal : 0 < (j : ℝ) := by exact_mod_cast hj
    have hlog := Real.log_le_log hjReal (hjUpper.le.trans hcap)
    rw [Real.log_rpow (zero_lt_one.trans hx')] at hlog
    linarith only [hlog]
  · have h := (div_le_iff₀ hDen).mp hjLower
    nlinarith only [h]
  · have hSub : (j : ℝ) - 1 < L := by linarith only [hjUpper]
    have h := (lt_div_iff₀ hDen).mp hSub
    nlinarith only [h, hsep]

@[simp]
theorem of_scale_F {x : ℕ} (hx : 1 < x) (F : ℝ)
    (hF : 1 ≤ F) (hlower : 100 * log 2 ≤ log F / 3)
    (hsep : 100 * log x ≤ log F)
    (hcap : 23 * log F / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ)) :
    (of_scale hx F hF hlower hsep hcap).F = F := rfl

theorem dyadic_cover {F₀ m : ℝ} (hF₀ : 0 ≤ F₀) (hlo : F₀ ≤ m)
    (k : ℕ) (hhi : m ≤ (2 : ℝ) ^ k * F₀) :
    ∃ i : Fin (k + 1), (2 : ℝ) ^ i.val * F₀ ≤ m ∧
      m ≤ 2 * ((2 : ℝ) ^ i.val * F₀) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    change (2 : ℝ) ^ 0 * F₀ ≤ m ∧ m ≤ 2 * ((2 : ℝ) ^ 0 * F₀)
    simp only [pow_zero, one_mul] at hhi ⊢
    exact ⟨hlo, hhi.trans (by linarith only [hF₀])⟩
  | succ k ih =>
    by_cases h : m ≤ (2 : ℝ) ^ k * F₀
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩
    · have hNext : (2 : ℝ) ^ (k + 1) * F₀ = 2 * ((2 : ℝ) ^ k * F₀) := by
        rw [pow_succ]
        ring
      exact ⟨⟨k, by omega⟩, (lt_of_not_ge h).le, hhi.trans_eq hNext⟩

theorem exists_dyadic {x : ℕ} (hx : 1 < x) {F₀ : ℝ} (hF₀ : 1 ≤ F₀)
    (hlower : 100 * log 2 ≤ log F₀ / 3)
    (hsep : 100 * log x ≤ log F₀) (k : ℕ)
    (hcap : 23 * log ((2 : ℝ) ^ k * F₀) / (10 * log x) + 1 ≤
      (x : ℝ) ^ (1 / 200 : ℝ)) :
    ∃ v : Fin (k + 1) → TestSpectrum.Window x,
      (∀ i, (v i).F = (2 : ℝ) ^ i.val * F₀) ∧
      ∀ m : ℝ, F₀ ≤ m → m ≤ (2 : ℝ) ^ k * F₀ →
        ∃ i, (v i).F ≤ m ∧ m ≤ 2 * (v i).F := by
  have hpos : 0 < F₀ := zero_lt_one.trans_le hF₀
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hDen : 0 < 10 * log x := by
    have hlogx := Real.log_pos hx'
    positivity
  let scale (i : Fin (k + 1)) := (2 : ℝ) ^ i.val * F₀
  have hMin (i : Fin (k + 1)) : F₀ ≤ scale i := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hpos.le
  have hMax (i : Fin (k + 1)) : scale i ≤ (2 : ℝ) ^ k * F₀ :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)) hpos.le
  have hCap (i : Fin (k + 1)) :
      23 * log (scale i) / (10 * log x) + 1 ≤ (x : ℝ) ^ (1 / 200 : ℝ) := by
    refine (add_le_add ?_ le_rfl).trans hcap
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log (hpos.trans_le (hMin i)) (hMax i))
        (by norm_num : (0 : ℝ) ≤ 23)) hDen.le
  let v (i : Fin (k + 1)) : TestSpectrum.Window x :=
    of_scale hx (scale i) (hF₀.trans (hMin i))
      (hlower.trans (div_le_div_of_nonneg_right (Real.log_le_log hpos (hMin i)) (by norm_num)))
      (hsep.trans (Real.log_le_log hpos (hMin i))) (hCap i)
  have heq (i : Fin (k + 1)) : (v i).F = (2 : ℝ) ^ i.val * F₀ := rfl
  refine ⟨v, heq, ?_⟩
  intro m hm hm'
  obtain ⟨i, hi⟩ := dyadic_cover hpos.le hm k hm'
  exact ⟨i, by simpa only [heq] using hi⟩

end FiveCycle.TestWindow
end

/- Upstream section ArcLower. -/
section
open scoped BigOperators ComplexConjugate

namespace FiveCycle.ArcLower

private theorem norm_pow_sub_one_le (u : ℂ) (hu : ‖u‖ = 1) (j : ℕ) :
    ‖u ^ j - 1‖ ≤ (j : ℝ) * ‖u - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show u ^ j.succ - 1 = (u ^ j - 1) * u + (u - 1) by rw [pow_succ]; ring]
    calc
      _ ≤ ‖(u ^ j - 1) * u‖ + ‖u - 1‖ := norm_add_le _ _
      _ = ‖u ^ j - 1‖ + ‖u - 1‖ := by rw [norm_mul, hu, mul_one]
      _ ≤ (j : ℝ) * ‖u - 1‖ + ‖u - 1‖ := add_le_add_left ih _
      _ = (j.succ : ℝ) * ‖u - 1‖ := by rw [Nat.cast_succ, add_mul, one_mul]

theorem lower {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {q : ℕ}
    (hnear : (q : ℝ) * ‖z - w‖ ≤ 1 / 10) :
    (q : ℝ) ^ 2 / 2 ≤ ‖∑ j ∈ Finset.range q, conj w ^ j * z ^ j‖ ^ 2 := by
  let u := conj w * z
  have hu : ‖u‖ = 1 := by
    change ‖conj w * z‖ = 1
    rw [norm_mul, Complex.norm_conj, hz, hw, one_mul]
  have hwOne : conj w * w = 1 := by simp [Complex.conj_mul', hw]
  have hDist : ‖u - 1‖ = ‖z - w‖ := by
    change ‖conj w * z - 1‖ = _
    rw [← hwOne, ← mul_sub, norm_mul, Complex.norm_conj, hw, one_mul]
  have hTerm (j : ℕ) (hj : j ∈ Finset.range q) : ‖u ^ j - 1‖ ≤ 1 / 10 := by
    have hjq : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    rw [← hDist] at hnear
    exact (norm_pow_sub_one_le u hu j).trans
      ((mul_le_mul_of_nonneg_right hjq (norm_nonneg _)).trans hnear)
  let S : ℂ := ∑ j ∈ Finset.range q, u ^ j
  have hError : ‖S - (q : ℂ)‖ ≤ (q : ℝ) * (1 / 10) := by
    change ‖(∑ j ∈ Finset.range q, u ^ j) - (q : ℂ)‖ ≤ _
    rw [show (q : ℂ) = ∑ _j ∈ Finset.range q, (1 : ℂ) by simp, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range q, ‖u ^ j - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range q, (1 / 10 : ℝ) := Finset.sum_le_sum hTerm
      _ = _ := by simp
  have hTriangle := norm_add_le S ((q : ℂ) - S)
  rw [show S + ((q : ℂ) - S) = (q : ℂ) by ring, Complex.norm_natCast, norm_sub_rev] at hTriangle
  have hLower : (9 / 10 : ℝ) * q ≤ ‖S‖ := by linarith only [hError, hTriangle]
  simp_rw [← mul_pow]
  change (q : ℝ) ^ 2 / 2 ≤ ‖S‖ ^ 2
  calc
    _ ≤ ((9 / 10 : ℝ) * q) ^ 2 := by nlinarith only [sq_nonneg (q : ℝ)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hLower 2

theorem power_pair (z : ℂ) (hz : ‖z‖ = 1) {i j : ℕ} (hij : j ≤ i) :
    z ^ i * conj (z ^ j) = z ^ (i - j) := by
  have hOne : z ^ j * conj (z ^ j) = 1 := by
    rw [Complex.mul_conj', norm_pow, hz]
    simp
  calc
    _ = z ^ (i - j) * (z ^ j * conj (z ^ j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
    _ = _ := by rw [hOne, mul_one]

end FiveCycle.ArcLower
end

/- Upstream section ArcMass. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.ArcMass

variable {ι : Type*} [Fintype ι]

private theorem pair (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {q : ℕ} {D : ℝ}
    (h : ∀ l : ℕ, 0 < l → l < q → ‖∑ i, z i ^ l‖ ≤ D)
    {a b : ℕ} (ha : a < q) (hb : b < q) (hne : a ≠ b) :
    ‖∑ i, z i ^ a * conj (z i ^ b)‖ ≤ D := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hh := h (b - a) (by omega) (by omega)
    rw [← Complex.norm_conj, map_sum]
    simp_rw [map_mul, starRingEnd_self_apply]
    have eq (i : ι) : conj (z i ^ a) * z i ^ b = z i ^ (b - a) :=
      (mul_comm _ _).trans (ArcLower.power_pair _ (hz i) hab.le)
    simp_rw [eq]
    exact hh
  · have eq (i : ι) := ArcLower.power_pair _ (hz i) hba.le
    simp_rw [eq]
    exact h (a - b) (by omega) (by omega)

theorem card_le (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) {q : ℕ}
    (hq : 0 < q) (h : ∀ l : ℕ, 0 < l → l < q →
      ‖∑ i, z i ^ l‖ ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (w : ℂ) (hw : ‖w‖ = 1) (U : Finset ι)
    (hu : ∀ i ∈ U, (q : ℝ) * ‖z i - w‖ ≤ 1 / 10) :
    (U.card : ℝ) * q ≤ 4 * (Fintype.card ι : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have upper := ConductorGram.energy_le (Finset.range q) Finset.univ
    (fun j i => z i ^ j) (fun j => conj w ^ j)
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) / (q : ℝ) ^ 2)
    (fun j _ => by simp [norm_pow, hw])
    (fun j _ i _ => by simp [norm_pow, hz])
    (fun _ ha _ hb he => pair z hz h (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) he)
  rw [Finset.card_range, Finset.card_univ] at upper
  have lo : (U.card : ℝ) * ((q : ℝ) ^ 2 / 2) ≤
      ∑ i, ‖∑ j ∈ Finset.range q, conj w ^ j * z i ^ j‖ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum (s := U)
      (fun i hi => ArcLower.lower (hz i) hw (hu i hi))) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      sq_nonneg _
  have aux : (q : ℝ) * ((Fintype.card ι : ℝ) / (q : ℝ) ^ 2) ≤ Fintype.card ι := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), sq, ← mul_assoc, mul_comm (q : ℝ)]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq)
  have he := (lo.trans upper).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl aux) hq'.le)
  apply le_of_mul_le_mul_right _ hq'
  linarith

end FiveCycle.ArcMass
end
