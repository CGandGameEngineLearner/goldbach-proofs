-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.ConstFieldBridge.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 7321ca911235917de90cddd4b211929ef37bbfefb73857f63dd7a3e27f20f313.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.LocalBaseA

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- The union `⋃_{d ≥ 1} {x ∈ E | x ^ (p ^ (t * d)) = x}` is an algebraic closure of
`k₁ = finSubfieldA E p t` inside an algebraically closed field `E` of characteristic `p`. -/
def constClosure (E : Type) [Field E] (p t : ℕ) [Fact p.Prime] [CharP E p] : Subfield E :=
  { carrier := {x : E | ∃ d : ℕ, 0 < d ∧ x ^ (p ^ (t * d)) = x}, add_mem' := fun {a b} ⟨da, hda, ha⟩ ⟨db, hdb, hb⟩ => by
      refine ⟨da * db, Nat.mul_pos hda hdb, ?_⟩
      rw [add_pow_char_pow]
      have ha' : a ^ (p ^ (t * (da * db))) = a := by
        rw [show t * (da * db) = t * da * db by ring, pow_mul]; exact IAN.pow_fixed ha db
      have hb' : b ^ (p ^ (t * (da * db))) = b := by
        rw [show t * (da * db) = t * db * da by ring, pow_mul]; exact IAN.pow_fixed hb da
      rw [ha', hb']
    zero_mem' := ⟨1, one_pos, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
    one_mem' := ⟨1, one_pos, one_pow _⟩
    neg_mem' := fun {a} ⟨da, hda, ha⟩ => by
      refine ⟨da, hda, ?_⟩
      by_cases hp : p = 2
      · subst hp
        have : -a = a := by
          have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
          linear_combination -h2 * a
        rw [this, ha]
      · have hodd : Odd (p ^ (t * da)) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
        rw [hodd.neg_pow, ha]
    mul_mem' := fun {a b} ⟨da, hda, ha⟩ ⟨db, hdb, hb⟩ => by
      refine ⟨da * db, Nat.mul_pos hda hdb, ?_⟩
      rw [mul_pow]
      have ha' : a ^ (p ^ (t * (da * db))) = a := by
        rw [show t * (da * db) = t * da * db by ring, pow_mul]; exact IAN.pow_fixed ha db
      have hb' : b ^ (p ^ (t * (da * db))) = b := by
        rw [show t * (da * db) = t * db * da by ring, pow_mul]; exact IAN.pow_fixed hb da
      rw [ha', hb']
    inv_mem' := fun {a} ⟨da, hda, ha⟩ => ⟨da, hda, by rw [inv_pow, ha]⟩ }

/-- Construct a single `κ`-algebra isomorphism `e_K0 : constClosure E p t ≃ₐ[κ] k` where
`k = AlgebraicClosure κ`, compatible with the Teichmüller lift `k₁ ≃+* κ` of `O`! -/
theorem exists_const_closure_equiv
    {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [Field κ] [Field k] [Algebra κ k] [IsAlgClosed k] [IsAlgClosure κ k]
    (e_k₁_κ : finSubfieldA E p t ≃+* κ) :
    let K₀ := constClosure E p t
    ∃ e_K0 : K₀ ≃+* k,
      (∀ z : finSubfieldA E p t,
        e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ k (e_k₁_κ z)) ∧
      (∀ (d : ℕ) (hd : 0 < d) (y : k),
        y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1) ∧
      (∀ (d : ℕ) (hd : 0 < d) (x : K₀),
        x.1 ^ (p ^ (t * d)) = x.1 → (e_K0 x) ^ (p ^ (t * d)) = e_K0 x) := by
  intro K₀
  let k₁ := finSubfieldA E p t
  letI : Algebra κ K₀ :=
    { algebraMap :=
        { toFun := fun a => ⟨(e_k₁_κ.symm a).1, ⟨1, one_pos, by rw [mul_one]; exact (e_k₁_κ.symm a).2⟩⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by simp)
          map_zero' := Subtype.ext (by simp)
          map_add' := fun a b => Subtype.ext (by simp) }
      smul := fun a x => ⟨(e_k₁_κ.symm a).1 * x.1, K₀.mul_mem ⟨1, one_pos, by rw [mul_one]; exact (e_k₁_κ.symm a).2⟩ x.2⟩
      commutes' := fun _ _ => Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ => Subtype.ext rfl }
  haveI : Algebra.IsAlgebraic κ K₀ := ⟨fun x => by
    obtain ⟨d, hd, hx⟩ := x.2
    have hq : 1 < p ^ (t * d) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos ht hd).ne'
    let P : Polynomial κ := Polynomial.X ^ (p ^ (t * d)) - Polynomial.X
    refine ⟨P, ?_, ?_⟩
    · intro h0
      have := congrArg (fun f : Polynomial κ => f.coeff 1) h0
      simp [P, Polynomial.coeff_X_pow, show (1 : ℕ) ≠ p ^ (t * d) by omega] at this
    · apply Subtype.ext
      simp only [P, map_sub, map_pow, Polynomial.aeval_X]
      exact sub_eq_zero.mpr hx⟩
  haveI : IsAlgClosed K₀ := by
    refine IsAlgClosed.of_exists_root K₀ fun P hP_mon hP_irr => ?_
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (P.map K₀.subtype) (by
      rw [Polynomial.degree_map]; exact hP_irr.degree_pos.ne')
    -- `r` is algebraic over `K₀`, hence algebraic over finite field `κ`, hence `r ^ (p^(t*d)) = r`!
    have hr_alg_K0 : IsAlgebraic K₀ r := by
      let : Algebra K₀ E := K₀.subtype.toAlgebra
      exact ⟨P, hP_mon.ne_zero, by
        rw [Polynomial.aeval_def]
        exact (by simpa [Polynomial.eval_map] using hr : Polynomial.eval₂ K₀.subtype r P = 0)⟩
    have hr_alg_κ :
        letI : Algebra κ E := (K₀.subtype.comp (algebraMap κ K₀)).toAlgebra
        IsAlgebraic κ r := by
      let : Algebra K₀ E := K₀.subtype.toAlgebra
      let : Algebra κ E := (K₀.subtype.comp (algebraMap κ K₀)).toAlgebra
      have : IsScalarTower κ K₀ E := IsScalarTower.of_algebraMap_eq' rfl
      have : Algebra.IsIntegral κ K₀ := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩
      exact (isIntegral_trans r hr_alg_K0.isIntegral).isAlgebraic
    haveI : Finite k₁ := by
      have hc := card_finSubfieldA E p t ht
      exact Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero t (Fact.out : p.Prime).ne_zero)
    haveI : Finite κ := Finite.of_equiv k₁ e_k₁_κ.toEquiv
    let : Algebra κ E := (K₀.subtype.comp (algebraMap κ K₀)).toAlgebra
    let L_r : IntermediateField κ E := IntermediateField.adjoin κ ({r} : Set E)
    have hr_in_K0 : r ∈ K₀ := by
      haveI : FiniteDimensional κ L_r :=
        IntermediateField.adjoin.finiteDimensional hr_alg_κ.isIntegral
      haveI : Finite L_r := Module.finite_of_finite κ
      letI : Fintype L_r := Fintype.ofFinite L_r
      have hcard : Nat.card L_r = (Nat.card κ) ^ Module.finrank κ L_r := by
        letI : Fintype κ := Fintype.ofFinite κ
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Module.card_eq_pow_finrank (K := κ) (V := L_r)
      let d := Module.finrank κ L_r
      have hd : 0 < d := Module.finrank_pos
      have hpow : (⟨r, IntermediateField.mem_adjoin_simple_self κ r⟩ : L_r) ^ (Nat.card L_r) =
          ⟨r, IntermediateField.mem_adjoin_simple_self κ r⟩ := by
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card _
      have hpow_E : r ^ (p ^ (t * d)) = r := by
        have h1 := congrArg Subtype.val hpow
        have hκc : Nat.card κ = p ^ t := by
          rw [← Nat.card_congr e_k₁_κ.toEquiv, card_finSubfieldA E p t ht]
        rw [hcard, hκc, ← pow_mul] at h1
        exact h1
      exact ⟨d, hd, hpow_E⟩
    refine ⟨⟨r, hr_in_K0⟩, ?_⟩
    apply K₀.subtype.injective
    rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂]
    simpa [Polynomial.eval_map] using hr
  haveI : IsAlgClosure κ K₀ := ⟨inferInstance, inferInstance⟩
  let e_alg : K₀ ≃ₐ[κ] k := IsAlgClosure.equiv κ K₀ k
  refine ⟨e_alg.toRingEquiv, fun z => ?_, fun d _ y hy => ?_, fun d _ x hx => ?_⟩
  · have hz : (⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ : K₀) = algebraMap κ K₀ (e_k₁_κ z) :=
      Subtype.ext (by change z.1 = (e_k₁_κ.symm (e_k₁_κ z)).1; simp)
    rw [hz]; exact e_alg.commutes (e_k₁_κ z)
  · have h := congrArg e_alg.symm hy
    rw [map_pow] at h
    exact congrArg Subtype.val h
  · have hx' : x ^ (p ^ (t * d)) = x := Subtype.ext hx
    have h := congrArg e_alg hx'
    rw [map_pow] at h
    exact h

end
end V4UMPA
