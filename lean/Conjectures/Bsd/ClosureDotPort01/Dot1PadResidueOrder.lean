import Conjectures.Bsd.ClosureDotPort01.Dot1PadResidualAlgebraicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Valuation.Integers
noncomputable section
namespace DOT1.S1PadResidual
open IsLocalRing IntermediateField Polynomial
private theorem localSmall (p : ℕ) [Fact p.Prime] (x : PadicComplex p) :
    (PadicComplex.valued p).v x < 1 ↔ ‖x‖ < 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_lt_one_iff (x := x)).symm
theorem residuePrimeToPOrder (p : ℕ) [hp : Fact p.Prime] (x : PadicComplexInt p)
    (hx : IsAlgebraic (Padic p) (x : PadicComplex p))
    (hu : ‖(x : PadicComplex p)‖ = 1) :
    ∃ n : ℕ, ¬p ∣ n ∧ residue _ x ^ n = 1 ∧
      ‖(x : PadicComplex p) ^ n - 1‖ < 1 := by
  classical
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  let L := ResidueField (PadicComplexInt p)
  letI : Algebra (ZMod p) L := (primeResidual p).toAlgebra
  let a : L := residue _ x
  have ha : a ≠ 0 := by
    intro h
    have hm := (residue_eq_zero_iff x).mp h
    have hv1 : (PadicComplex.valued p).v (x : PadicComplex p) = 1 := by
      apply le_antisymm x.property
      by_contra! hs
      have hn := (localSmall p (x : PadicComplex p)).mp hs
      rw [hu] at hn
      exact (lt_irrefl (1 : ℝ)) hn
    let y : PadicComplexInt p := ⟨(x : PadicComplex p)⁻¹, by
      change (PadicComplex.valued p).v ((x : PadicComplex p)⁻¹) ≤ 1
      rw [Valuation.map_inv,hv1,inv_one]⟩
    have hxy : x * y = 1 := by
      apply Subtype.ext
      change (x : PadicComplex p) * (x : PadicComplex p)⁻¹ = 1
      exact mul_inv_cancel₀ (norm_pos_iff.mp (by rw [hu]; norm_num))
    have hunit : IsUnit x := isUnit_iff_exists_inv.mpr ⟨y,hxy⟩
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hm)) hunit
  have halg : IsAlgebraic (ZMod p) a := residueIsAlgebraic p x hx
  let K := IntermediateField.adjoin (ZMod p) ({a} : Set L)
  letI : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  let d := Module.finrank (ZMod p) K
  letI : Fintype K := Fintype.ofEquiv (Fin d → ZMod p)
    (Module.finBasis (ZMod p) K).equivFun.toEquiv.symm
  let b : K := ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hb : b ≠ 0 := by
    intro h
    exact ha (congrArg Subtype.val h)
  have hd : 0 < d := Module.finrank_pos
  have hcard : Fintype.card K = p ^ d := by
    calc
      Fintype.card K = Fintype.card (Fin d → ZMod p) :=
        Fintype.card_congr (Module.finBasis (ZMod p) K).equivFun.toEquiv
      _ = p ^ d := by rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  let n := p ^ d - 1
  have hn : ¬p ∣ n := by
    intro h
    have hpos : 1 < p ^ d := one_lt_pow₀ hp.1.one_lt hd.ne'
    have h1 := Nat.dvd_sub (dvd_pow_self p hd.ne') h
    change p ∣ p ^ d - (p ^ d - 1) at h1
    rw [Nat.sub_sub_self hpos.le] at h1
    exact hp.1.not_dvd_one h1
  have hpow := FiniteField.pow_card_sub_one_eq_one b hb
  rw [hcard] at hpow
  have hres : a ^ n = 1 := by
    have hbpow : b ^ n = (1 : K) := hpow
    change (b : L) ^ n = 1
    calc
      _ = K.val (b ^ n) := (map_pow K.val b n).symm
      _ = K.val 1 := congrArg (fun z : K => K.val z) hbpow
      _ = 1 := map_one K.val
  refine ⟨n, hn, hres, ?_⟩
  have hz : residue (PadicComplexInt p) (x ^ n - 1) = 0 := by
    rw [map_sub, map_pow, map_one, show residue (PadicComplexInt p) x ^ n = 1 from hres, sub_self]
  have hmem := (residue_eq_zero_iff (x ^ n - 1)).mp hz
  have hnu : ¬ IsUnit (x ^ n - 1 : PadicComplexInt p) :=
    mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)
  let z : PadicComplexInt p := x ^ n - 1
  have hvlt : (PadicComplex.valued p).v (z : PadicComplex p) < 1 := by
    by_contra! hv
    have he : (PadicComplex.valued p).v (z : PadicComplex p)=1 := le_antisymm z.property hv
    have hz' : (z : PadicComplex p)≠0 := by
      intro h0
      rw [h0, map_zero] at he
      exact zero_ne_one he
    let iz : PadicComplexInt p := ⟨(z : PadicComplex p)⁻¹, by
      change (PadicComplex.valued p).v ((z : PadicComplex p)⁻¹)≤1
      rw [Valuation.map_inv,he,inv_one]⟩
    apply hnu
    exact isUnit_iff_exists_inv.mpr ⟨iz,by
      apply Subtype.ext
      change (z : PadicComplex p)*(z : PadicComplex p)⁻¹=1
      exact mul_inv_cancel₀ hz'⟩
  exact (localSmall p (z : PadicComplex p)).mp hvlt
private theorem closeRoot (p : ℕ) [Fact p.Prime]
    (y : PadicComplex p) (n : ℕ) (hn : n ≠ 0)
    (hs : ‖y ^ n - 1‖ < 1) :
    ∃ z : PadicComplex p, z ^ n = 1 ∧ ‖y - z‖ < 1 := by
  classical
  let f : (PadicComplex p)[X] := X ^ n - 1
  have hm : f.Monic := Polynomial.monic_X_pow_sub_one hn
  have hf : f.Splits := IsAlgClosed.splits f
  by_contra hbad
  have hfactor : ∀ z ∈ f.roots, (1 : ℝ) ≤ ‖y - z‖ := by
    intro z hz
    have hr : z ^ n = 1 := by
      apply sub_eq_zero.mp
      simpa only [f, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_one] using
        (Polynomial.mem_roots hm.ne_zero).mp hz
    exact le_of_not_gt (fun h => hbad ⟨z, hr, h⟩)
  have hlower : ∀ s : Multiset (PadicComplex p),
      (∀ z ∈ s, (1 : ℝ) ≤ ‖y - z‖) → 1 ≤ ‖(s.map (fun z => y - z)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons z s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      have h₁ := h z (by simp)
      have h₂ := ih (fun t ht => h t (by simp [ht]))
      simpa only [one_mul] using mul_le_mul h₁ h₂ zero_le_one (norm_nonneg (y - z))
  have hprod := hlower f.roots hfactor
  rw [← hf.eval_eq_prod_roots_of_monic hm y] at hprod
  have hsmall : ‖f.eval y‖ < 1 := by
    simpa only [f, eval_sub, eval_pow, eval_X, eval_one] using hs
  exact (not_lt_of_ge hprod) hsmall

theorem residueRootLift (p : ℕ) [Fact p.Prime] (x : PadicComplexInt p)
    (hx : IsAlgebraic (Padic p) (x : PadicComplex p))
    (hu : ‖(x : PadicComplex p)‖ = 1) :
    ∃ n : ℕ, ¬p ∣ n ∧ ∃ z : PadicComplex p,
      z ^ n = 1 ∧ ‖(x : PadicComplex p) - z‖ < 1 := by
  obtain ⟨n, hn, _, hs⟩ := residuePrimeToPOrder p x hx hu
  refine ⟨n, hn, closeRoot p _ n ?_ hs⟩
  intro h0
  exact hn (h0 ▸ dvd_zero p)
end DOT1.S1PadResidual
