import Conjectures.ArxivProblems.HoweRigidTwo.Quadratic

/-! The prime factors on which the restriction is nontrivial give the
divisor indexing each quadratic obstruction. -/

open Finset
open scoped Classical BigOperators
namespace RigidTwo.Symbols
open NeighbourClass MasterCrt LocalPrescription
noncomputable section

variable {S : Finset ℕ} {z R : ℕ}

def atPrime (h : Primes S) (q : S) : Char (modulus S) →* Char q.val :=
  localChar (MasterCrt.split h).symm q

theorem factor_value (h : Primes S) (ξ : Char (modulus S)) (x : (ZMod (modulus S))ˣ) :
    ξ (Additive.ofMul x) =
      ∏ q : S, atPrime h q ξ (Additive.ofMul (MasterCrt.split h x q)) := by
  let g : (ZMod (modulus S))ˣ →* ℂ := ξ.toMonoidHom
  let f := MasterCrt.split h
  change g x = _
  calc
    g x = g (f.symm (∏ q, Pi.mulSingle q (f x q))) := by
      rw [univ_prod_mulSingle (f x),MulEquiv.symm_apply_apply]
    _ = _ := by
      rw [map_prod,map_prod]
      refine prod_congr rfl fun q _ => ?_
      change g _ = g (axis f.symm q (f x q))
      congr 1
      apply f.injective
      rw [MulEquiv.apply_symm_apply]
      ext k
      by_cases he : k = q
      · subst k; simp [axis]
      · simp [axis,he]

def support (h : Primes S) (ξ : Char (modulus S)) : Finset S :=
  univ.filter (fun q : S => atPrime h q ξ ≠ 1)

theorem factor_support (h : Primes S) (ξ : Char (modulus S)) (x : (ZMod (modulus S))ˣ) :
    ξ (Additive.ofMul x) =
      ∏ q ∈ support h ξ, atPrime h q ξ (Additive.ofMul (MasterCrt.split h x q)) := by
  rw [factor_value h ξ x]
  symm
  refine prod_filter_of_ne ?_
  intro q _ hx hq
  rw [hq,one_apply] at hx
  contradiction

theorem divisor_of_character (h : Primes S)
    (hz : 2 < z) (hlarge : ∀ q ∈ S, z ≤ q) (ξ : Char (modulus S))
    (hξ : ξ^2 = 1) (hne : ξ ≠ 1) :
    ∃ D : ℕ, z ≤ D ∧ D ∣ modulus S ∧
      ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ∀ x : (ZMod (modulus S))ˣ,
        (x : ZMod (modulus S)) = p → ξ (Additive.ofMul x) = (chi (D : ZMod p) : ℂ) := by
  have hu : (support h ξ).Nonempty := by
    by_contra! hs
    apply hne
    apply DFunLike.ext
    intro y
    change ξ (Additive.ofMul y.toMul) = (1:ℂ)
    rw [factor_support h,hs,prod_empty]
  let D := ∏ q ∈ support h ξ, q.val
  have hd : 0 < D := prod_pos fun q _ => (h _ q.property).pos
  have hsz : z ≤ D := by
    obtain ⟨q,hq⟩ := hu
    exact (hlarge _ q.property).trans (Nat.le_of_dvd hd (dvd_prod_of_mem _ hq))
  have hdiv : D ∣ modulus S := by
    have he : (∏ q : S, q.val) = modulus S := prod_attach S id
    rw [← he]
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  refine ⟨D,hsz,hdiv,?_⟩
  intro p hp hp4 x hx
  rw [factor_support h ξ x,chi_prod]
  refine prod_congr rfl ?_
  intro q hq
  haveI : Fact q.val.Prime := ⟨h _ q.property⟩
  have hsq : (atPrime h q ξ)^2 = 1 := by rw [← map_pow,hξ,map_one]
  exact reciprocity _ hsq (mem_filter.mp hq).2 (hz.trans_le (hlarge _ q.property)).ne'
    hp4 _ (split_nat h x p hx q)

theorem represent (hr : Squarefree R) (hz : 2 < z)
    (hlarge : ∀ q ∈ R.primeFactors, z ≤ q) (ξ : Char R)
    (hξ : ξ^2 = 1) (hne : ξ ≠ 1) :
    ∃ D : ℕ, z ≤ D ∧ D ∣ R ∧
      ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ∀ x : (ZMod R)ˣ,
        (x : ZMod R) = p → ξ (Additive.ofMul x) = (chi (D : ZMod p) : ℂ) := by
  have hp : Primes R.primeFactors := fun _ h => Nat.prime_of_mem_primeFactors h
  have hh := divisor_of_character hp hz hlarge
  rw [show modulus R.primeFactors = R from Nat.prod_primeFactors_of_squarefree hr] at hh
  exact hh ξ hξ hne

end
end RigidTwo.Symbols
