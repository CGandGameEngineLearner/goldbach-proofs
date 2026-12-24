import Mathlib
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Defs
namespace DOT1.TameCyclotomicCover
open NumberField IntermediateField
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.ShaFiniteness
open scoped BigOperators
def tameRoots (p : Nat.Primes) : Set ℂ :=
  {x | ∃ n : ℕ, ¬ p.val ∣ n ∧ x ^ n = 1}
private theorem finite_common_order (p : Nat.Primes) (T : Finset ℂ)
    (hT : ∀ z ∈ T, ∃ n : ℕ, ¬ p.val ∣ n ∧ z ^ n = 1) :
    ∃ N : ℕ, ¬ p.val ∣ N ∧ ∀ z ∈ T, z ^ N = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      refine ⟨1, ?_, by simp⟩
      intro hd
      exact p.prop.ne_one (Nat.dvd_one.mp hd)
  | @insert a T ha ih =>
      obtain ⟨n,hn,hna⟩ := hT a (Finset.mem_insert_self a T)
      obtain ⟨m,hm,hmT⟩ := ih (fun z hz => hT z (Finset.mem_insert_of_mem hz))
      refine ⟨n * m, p.prop.not_dvd_mul hn hm, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [pow_mul, hna, one_pow]
      · rw [mul_comm n m, pow_mul, hmT z hz, one_pow]
theorem finite_cyclotomic_cover {p : Nat.Primes} (e : Pad p) {z : ℂ}
    (hz : z ∈ padQ e ⊔ adjoin ℚ (tameRoots p)) :
    ∃ (N : ℕ) (ζ : ℂ), ¬ p.val ∣ N ∧ IsPrimitiveRoot ζ N ∧
      z ∈ adjoin ℚ ({ζ} : Set ℂ) ⊔ padQ e := by
  classical
  have hz' : z ∈ adjoin (padQ e) (tameRoots p) := by
    change z ∈ (adjoin (padQ e) (tameRoots p)).restrictScalars ℚ
    rw [restrictScalars_adjoin_eq_sup]
    exact hz
  obtain ⟨T,hT,hzT⟩ := IntermediateField.exists_finset_of_mem_adjoin (F := padQ e) hz'
  obtain ⟨N,hN,hpow⟩ := finite_common_order p T (fun a ha => hT ha)
  have hN0 : N ≠ 0 := by
    intro h
    exact hN (h.symm ▸ dvd_zero _)
  letI : NeZero N := ⟨hN0⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0
  let F : Amb := adjoin ℚ ({ζ} : Set ℂ)
  have hTF : (T : Set ℂ) ⊆ (F : Set ℂ) := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one (hpow x hx)
    exact pow_mem (subset_adjoin ℚ _ (by simp : ζ ∈ ({ζ} : Set ℂ))) k
  have hzFin : z ∈ padQ e ⊔ adjoin ℚ (T : Set ℂ) := by
    rw [← restrictScalars_adjoin_eq_sup]
    exact hzT
  have hf : adjoin ℚ (T : Set ℂ) ≤ F := adjoin_le_iff.mpr hTF
  refine ⟨N,ζ,hN,hζ,?_⟩
  change z ∈ F ⊔ padQ e
  rw [sup_comm]
  exact (sup_le_sup le_rfl hf) hzFin
theorem cyclotomic_unram (F : Type*) [Field F] [NumberField F]
    (N : ℕ) [NeZero N] [IsCyclotomicExtension {N} ℚ F]
    {p : Nat.Primes} (hp : ¬ p.val ∣ N) : Unram F p := by
  intro hd
  have hD : p.val ∣ (NumberField.discr F).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  rw [IsCyclotomicExtension.Rat.natAbs_discr N F] at hD
  let D : ℕ := ∏ q ∈ N.primeFactors, q ^ (N.totient / (q - 1))
  have hdiv : D ∣ N ^ N.totient := Nat.prod_primeFactors_pow_totient_ediv_dvd N
  have hquot : N ^ N.totient / D ∣ N ^ N.totient :=
    ⟨D,(Nat.div_mul_cancel hdiv).symm⟩
  exact hp (p.prop.dvd_of_dvd_pow (dvd_trans hD hquot))
theorem exists_unramified_cyclotomic_cover {p : Nat.Primes} (e : Pad p) {z : ℂ}
    (hz : z ∈ padQ e ⊔ adjoin ℚ (tameRoots p)) :
    ∃ (F : Amb) (hF : NumberField F),
      letI : NumberField F := hF
      IsGalois ℚ F ∧ Unram F p ∧ z ∈ F ⊔ padQ e := by
  obtain ⟨N,ζ,hN,hζ,hzF⟩ := finite_cyclotomic_cover e hz
  letI : NeZero N := ⟨by intro h; exact hN (h.symm ▸ dvd_zero _)⟩
  let F : Amb := adjoin ℚ ({ζ} : Set ℂ)
  letI : IsCyclotomicExtension {N} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  letI : NumberField F := IsCyclotomicExtension.numberField {N} ℚ F
  letI : IsGalois ℚ F := IsCyclotomicExtension.isGalois {N} ℚ F
  exact ⟨F,inferInstance,inferInstance,cyclotomic_unram F N hN,hzF⟩
end DOT1.TameCyclotomicCover
