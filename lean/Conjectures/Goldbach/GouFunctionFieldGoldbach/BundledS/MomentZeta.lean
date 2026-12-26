import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Basic
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.BorelDwork
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.HyperKloosterman
section
-- Adapted from Deligne1977HyperKloostermanKl3PrimeBound/HyperKloosterman by @yanshaokai 63445203fd.

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/Kloosterman/HyperKloosterman.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

open Finset

section HyperbolaFinset

variable {R : Type*} [CommRing R] [Fintype Rˣ] [DecidableEq Rˣ]

def Units.hyperbolaFinset (k : ℕ) (c : Rˣ) : Finset (Fin k → Rˣ) :=
  univ.filter fun u : Fin k → Rˣ ↦ ∏ i, u i = c

theorem Units.hyperbolaFinset_def (k : ℕ) (c : Rˣ) :
    Units.hyperbolaFinset k c = univ.filter fun u : Fin k → Rˣ ↦ ∏ i, u i = c := by rfl

@[simp] theorem Units.mem_hyperbolaFinset {k : ℕ} {c : Rˣ} {u : Fin k → Rˣ} :
    u ∈ Units.hyperbolaFinset k c ↔ ∏ i, u i = c := by
  simp only [Units.hyperbolaFinset_def, mem_filter, mem_univ, true_and]

theorem Units.comp_perm_mem_hyperbolaFinset_iff {k : ℕ} {c : Rˣ}
    (σ : Equiv.Perm (Fin k)) {u : Fin k → Rˣ} :
    (u ∘ σ) ∈ Units.hyperbolaFinset k c ↔ u ∈ Units.hyperbolaFinset k c := by
  simp only [Units.mem_hyperbolaFinset, Function.comp_apply, Equiv.prod_comp σ]

theorem Units.map_perm_hyperbolaFinset {k : ℕ} (c : Rˣ) (σ : Equiv.Perm (Fin k)) :
    (Units.hyperbolaFinset k c).map (Equiv.arrowCongr σ (Equiv.refl Rˣ)).toEmbedding =
      Units.hyperbolaFinset k c := by
  ext u
  rw [mem_map_equiv]
  have hsymm : (Equiv.arrowCongr σ (Equiv.refl Rˣ)).symm u = u ∘ σ := by
    ext i; simp only [Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.arrowCongr_apply,
      Equiv.refl_apply, Equiv.symm_symm, Function.comp_apply]
  rw [hsymm]
  exact Units.comp_perm_mem_hyperbolaFinset_iff σ

private lemma card_hyperbolaFinset_succ (k : ℕ) (c : Rˣ) :
    #(Units.hyperbolaFinset (k + 1) c) =
      ∑ u : Rˣ, #(Units.hyperbolaFinset k (c * u⁻¹)) := by
  rw [← card_sigma]
  refine card_bij
    (fun (v : Fin (k + 1) → Rˣ) _ ↦ ⟨v (Fin.last k), Fin.init v⟩)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun ⟨u, w⟩ hw ↦ ?_)
  · rw [mem_sigma, Units.mem_hyperbolaFinset]
    rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc] at hv
    exact ⟨mem_univ _, eq_mul_inv_of_mul_eq hv⟩
  · injection h with hlast hinit
    exact funext (Fin.lastCases hlast fun j ↦ congrFun hinit j)
  · rw [mem_sigma, Units.mem_hyperbolaFinset] at hw
    let v : Fin (k + 1) → Rˣ := Fin.snoc w u
    refine ⟨v, ?_, ?_⟩
    · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw.2, inv_mul_cancel_right]
    · refine Sigma.ext (by simp [v]) (heq_of_eq ?_)
      ext j; simp [v, Fin.init]

theorem Units.card_hyperbolaFinset {k : ℕ} (hk : 1 ≤ k) (c : Rˣ) :
    #(Units.hyperbolaFinset k c) = Fintype.card Rˣ ^ (k - 1) := by
  induction k, hk using Nat.le_induction generalizing c with
  | base =>
    rw [Nat.sub_self, pow_zero]
    have h1 : Units.hyperbolaFinset 1 c = {fun _ ↦ c} := by
      ext u; simp [Units.mem_hyperbolaFinset, funext_iff, Fin.forall_fin_one]
    rw [h1, card_singleton]
  | succ m hm ih =>
    rw [card_hyperbolaFinset_succ, Nat.add_sub_cancel]
    simp_rw [ih]
    rw [sum_const, card_univ, Nat.nsmul_eq_mul]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ']

end HyperbolaFinset

namespace AddChar

section DefsAndSpecializations

variable {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]

noncomputable def hyperKloostermanSum (ψ : AddChar R S) (k : ℕ) (c : Rˣ) : S := by
  classical exact ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, (u i : R))

theorem hyperKloostermanSum_def [DecidableEq Rˣ] (ψ : AddChar R S) (k : ℕ) (c : Rˣ) :
    hyperKloostermanSum ψ k c = ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, (u i : R)) := by
  simp only [hyperKloostermanSum, Units.hyperbolaFinset_def]
  congr 1; ext u; simp only [mem_filter, mem_univ, true_and]

@[simp] theorem hyperKloostermanSum_zero [DecidableEq Rˣ] (ψ : AddChar R S) (c : Rˣ) :
    hyperKloostermanSum ψ 0 c = if c = 1 then 1 else 0 := by
  rw [hyperKloostermanSum_def]
  by_cases hc : c = 1
  · subst hc
    have h1 : Units.hyperbolaFinset 0 (1 : Rˣ) = {Fin.elim0} := by
      ext u; simp [Units.mem_hyperbolaFinset, Subsingleton.elim u Fin.elim0]
    rw [h1, sum_singleton, Fintype.sum_empty, ψ.map_zero_eq_one, ite_eq_left rfl]
  · have hemp : Units.hyperbolaFinset 0 c = ∅ := by
      ext u; simp [Units.mem_hyperbolaFinset, Ne.symm hc]
    rw [hemp, sum_empty, ite_eq_right hc]

@[simp] theorem hyperKloostermanSum_one (ψ : AddChar R S) (c : Rˣ) :
    hyperKloostermanSum ψ 1 c = ψ (c : R) := by
  classical
  rw [hyperKloostermanSum_def]
  have h1 : Units.hyperbolaFinset 1 c = {fun _ ↦ c} := by
    ext u; simp [Units.mem_hyperbolaFinset, funext_iff, Fin.forall_fin_one]
  rw [h1, sum_singleton, Fintype.sum_unique]

@[simp] theorem hyperKloostermanSum_one_left {k : ℕ} (hk : 1 ≤ k) (c : Rˣ) :
    hyperKloostermanSum (1 : AddChar R S) k c = (Fintype.card Rˣ : S) ^ (k - 1) := by
  classical
  rw [hyperKloostermanSum_def]
  simp only [one_apply, sum_const, Units.card_hyperbolaFinset hk, nsmul_one, Nat.cast_pow]

theorem hyperKloostermanSum_eq_sum_comp_perm [DecidableEq Rˣ] (ψ : AddChar R S) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (c : Rˣ) :
    hyperKloostermanSum ψ k c =
      ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, ((u (σ i) : Rˣ) : R)) := by
  rw [hyperKloostermanSum_def]
  exact sum_congr rfl fun u _ ↦ congrArg ψ (Equiv.sum_comp σ (fun i ↦ (u i : R))).symm

theorem hyperKloostermanSum_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Fintype R₁ˣ] [Fintype R₂ˣ] (e : R₁ ≃+* R₂) (ψ : AddChar R₂ S) (k : ℕ) (c : R₁ˣ) :
    hyperKloostermanSum (ψ.compAddMonoidHom e.toAddMonoidHom) k c =
      hyperKloostermanSum ψ k (Units.mapEquiv e.toMulEquiv c) := by
  classical
  rw [hyperKloostermanSum_def, hyperKloostermanSum_def]
  let eu : R₁ˣ ≃* R₂ˣ := Units.mapEquiv e.toMulEquiv
  refine sum_bij (fun u _ i ↦ eu (u i)) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun v hv ↦ ?_) (fun u _ ↦ ?_)
  · rw [Units.mem_hyperbolaFinset] at hu ⊢
    rw [← map_prod eu, hu]
  · exact funext fun i ↦ eu.injective (congrFun h i)
  · rw [Units.mem_hyperbolaFinset] at hv
    refine ⟨fun i ↦ eu.symm (v i), ?_, funext fun i ↦ eu.apply_symm_apply (v i)⟩
    rw [Units.mem_hyperbolaFinset]
    apply eu.injective
    rw [map_prod eu]
    simp only [MulEquiv.apply_symm_apply]
    exact hv
  · simp only [compAddMonoidHom_apply]
    have he (x : R₁) : e.toAddMonoidHom x = e x := rfl
    have heu (x : R₁ˣ) : ((eu x : R₂ˣ) : R₂) = e (x : R₁) := rfl
    rw [he, map_sum]
    exact congrArg ψ (sum_congr rfl fun i _ ↦ (heu (u i)).symm)

end DefsAndSpecializations

end AddChar

theorem RingHom.map_hyperKloostermanSum {R S₁ S₂ : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S₁] [CommSemiring S₂]
    (f : S₁ →+* S₂) (ψ : AddChar R S₁) (k : ℕ) (c : Rˣ) :
    f (AddChar.hyperKloostermanSum ψ k c) = AddChar.hyperKloostermanSum (f.toMonoidHom.compAddChar ψ) k c := by
  classical simp [AddChar.hyperKloostermanSum_def, map_sum]

namespace AddChar

section DefsAndSpecializations

variable {R : Type*} [CommRing R] [Fintype Rˣ]

theorem star_hyperKloostermanSum_of_norm_eq_one {ψ : AddChar R ℂ} (hψ : ∀ x : R, ‖ψ x‖ = 1)
    (k : ℕ) (c : Rˣ) :
    star (hyperKloostermanSum ψ k c) = hyperKloostermanSum ψ⁻¹ k c := by
  classical
  have hψinv (x : R) : star (ψ x) = ψ⁻¹ x := by
    rw [RCLike.star_def, ← Complex.inv_eq_conj (hψ x), inv_apply, ψ.map_neg_eq_inv]
  rw [hyperKloostermanSum_def, hyperKloostermanSum_def, star_sum]
  exact sum_congr rfl fun _ _ ↦ hψinv _

theorem star_hyperKloostermanSum [Finite R] (ψ : AddChar R ℂ) (k : ℕ) (c : Rˣ) :
    star (hyperKloostermanSum ψ k c) = hyperKloostermanSum ψ⁻¹ k c :=
  star_hyperKloostermanSum_of_norm_eq_one ψ.norm_apply k c

end DefsAndSpecializations

section ConvolutionAndProd

theorem hyperKloostermanSum_succ {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]
    (ψ : AddChar R S) (k : ℕ) (c : Rˣ) :
    hyperKloostermanSum ψ (k + 1) c =
      ∑ u : Rˣ, hyperKloostermanSum ψ k (c * u⁻¹) * ψ (u : R) := by
  classical
  simp_rw [hyperKloostermanSum_def, sum_mul]
  have hsig :
      (∑ u : Rˣ, ∑ w ∈ Units.hyperbolaFinset k (c * u⁻¹), ψ (∑ i, (w i : R)) * ψ (u : R)) =
      ∑ p ∈ univ.sigma (fun u : Rˣ ↦ Units.hyperbolaFinset k (c * u⁻¹)),
        ψ (∑ i, (p.2 i : R)) * ψ (p.1 : R) :=
    (sum_sigma univ (fun u : Rˣ ↦ Units.hyperbolaFinset k (c * u⁻¹))
      (fun p ↦ ψ (∑ i, (p.2 i : R)) * ψ (p.1 : R))).symm
  rw [hsig]
  refine sum_bij
    (fun (v : Fin (k + 1) → Rˣ) _ ↦ ⟨v (Fin.last k), Fin.init v⟩)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun ⟨u, w⟩ hw ↦ ?_) (fun v _ ↦ ?_)
  · rw [mem_sigma, Units.mem_hyperbolaFinset]
    rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc] at hv
    exact ⟨mem_univ _, eq_mul_inv_of_mul_eq hv⟩
  · injection h with hlast hinit
    exact funext (Fin.lastCases hlast fun j ↦ congrFun hinit j)
  · rw [mem_sigma, Units.mem_hyperbolaFinset] at hw
    let v : Fin (k + 1) → Rˣ := Fin.snoc w u
    refine ⟨v, ?_, ?_⟩
    · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw.2, inv_mul_cancel_right]
    · refine Sigma.ext (by simp [v]) (heq_of_eq ?_)
      ext j; simp [v, Fin.init]
  · rw [Fin.sum_univ_castSucc, ψ.map_add_eq_mul]; rfl

end ConvolutionAndProd

end AddChar

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.FiniteFieldModel
section
-- Adapted from Deligne1977HyperKloostermanKl3PrimeBound/FiniteFieldModel by @yanshaokai 63445203fd.

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FiniteFieldModel.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace GammaDwork

open scoped BigOperators

section CanonicalFiniteField

theorem deligne_hyperKloosterman_bound_one {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (a : Eˣ) :
    ‖AddChar.hyperKloostermanSum ψ 1 a‖ ≤
      (1 : ℝ) * (Fintype.card E : ℝ) ^ (((1 : ℝ) - 1) / 2) := by
  rw [AddChar.hyperKloostermanSum_one, ψ.norm_apply]
  norm_num

abbrev FqSubfield (p d : ℕ) [Fact p.Prime] (m : ℕ) :
    Subfield (AlgebraicClosure (ZMod p)) := {
  carrier := {x | x ^ (p ^ (max 1 d * max 1 m)) = x}
  mul_mem' {x y} hx hy := by
    change (x * y) ^ (p ^ (max 1 d * max 1 m)) = x * y
    rw [mul_pow, hx, hy]
  one_mem' := one_pow _
  , add_mem' {x y} hx hy := by
    change (x + y) ^ (p ^ (max 1 d * max 1 m)) = x + y
    rw [add_pow_char_pow, hx, hy]
  zero_mem' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  neg_mem' {x} hx := by
    change (-x) ^ (p ^ (max 1 d * max 1 m)) = -x
    have h := add_pow_char_pow (-x) x p (max 1 d * max 1 m)
    rw [neg_add_cancel, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), hx] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  inv_mem' {x} hx := by
    change x⁻¹ ^ (p ^ (max 1 d * max 1 m)) = x⁻¹
    rw [inv_pow, hx]
}

lemma mem_fqSubfield {p d m : ℕ} [Fact p.Prime] {x : AlgebraicClosure (ZMod p)} :
    x ∈ FqSubfield p d m ↔ x ^ (p ^ (max 1 d * max 1 m)) = x :=
  Iff.rfl

lemma mem_fqSubfield_of_pos {p d m : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (hm : 1 ≤ m)
    {x : AlgebraicClosure (ZMod p)} :
    x ∈ FqSubfield p d m ↔ x ^ (p ^ (d * m)) = x := by
  rw [mem_fqSubfield, max_eq_right hd, max_eq_right hm]

instance instCharPFqSubfield (p d m : ℕ) [Fact p.Prime] : CharP (FqSubfield p d m) p :=
  (RingHom.charP_iff_charP (FqSubfield p d m).subtype p).mpr inferInstance

instance instAlgebraZModFqSubfield (p d m : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (FqSubfield p d m) :=
  ZMod.algebra (FqSubfield p d m) p

private lemma pow_char_pow_mul_eq {K : Type*} [CommMonoid K] {x : K} {q : ℕ}
    (hx : x ^ q = x) : ∀ t : ℕ, 1 ≤ t → x ^ (q ^ t) = x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simpa using hx
  | succ k hk ih => rw [pow_succ, pow_mul, ih, hx]

private lemma card_roots_X_pow_sub_X (p k : ℕ) [Fact p.Prime]
    [DecidableEq (AlgebraicClosure (ZMod p))] (hk : 1 ≤ k) :
    ((Polynomial.X ^ (p ^ k) - Polynomial.X :
      Polynomial (AlgebraicClosure (ZMod p))).roots.toFinset).card = p ^ k := by
  let P : Polynomial (AlgebraicClosure (ZMod p)) := Polynomial.X ^ (p ^ k) - Polynomial.X
  have h1 : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hderiv : Polynomial.derivative P = -1 := by
    rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hpk : ((p ^ k : ℕ) : AlgebraicClosure (ZMod p)) = 0 :=
      (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p (p ^ k)).mpr
        (dvd_pow_self p (by omega))
    rw [hpk, map_zero, zero_mul, zero_sub]
  have hsep : P.Separable := by
    rw [Polynomial.Separable, hderiv]
    exact ⟨0, -1, by ring⟩
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    ← (IsAlgClosed.splits P).natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_X h1]

instance instFiniteFqSubfield (p d m : ℕ) [Fact p.Prime] : Finite (FqSubfield p d m) := by
  classical
  let N := max 1 d * max 1 m
  have hN : 1 ≤ N := Nat.mul_pos (le_max_left 1 d) (le_max_left 1 m)
  let P : Polynomial (AlgebraicClosure (ZMod p)) := Polynomial.X ^ (p ^ N) - Polynomial.X
  have hP0 : P ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  refine Finite.of_injective
    (fun x : FqSubfield p d m => (⟨x.1, by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      exact x.2⟩ : P.roots.toFinset)) ?_
  intro x y h
  exact Subtype.ext (congr_arg (fun z : P.roots.toFinset => z.1) h)

noncomputable instance instFintypeFqSubfield (p d m : ℕ) [Fact p.Prime] :
    Fintype (FqSubfield p d m) :=
  Fintype.ofFinite _

noncomputable instance instFintypeFqSubfieldUnits (p d m : ℕ) [Fact p.Prime] :
    Fintype (FqSubfield p d m)ˣ :=
  Fintype.ofFinite _

theorem card_fqSubfield_eq (p d m : ℕ) [Fact p.Prime] :
    Fintype.card (FqSubfield p d m) = p ^ (max 1 d * max 1 m) := by
  classical
  let N := max 1 d * max 1 m
  have hN : 1 ≤ N := Nat.mul_pos (le_max_left 1 d) (le_max_left 1 m)
  let P : Polynomial (AlgebraicClosure (ZMod p)) := Polynomial.X ^ (p ^ N) - Polynomial.X
  have hP0 : P ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  let e : FqSubfield p d m ≃ P.roots.toFinset :=
    { toFun := fun x => ⟨x.1, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact x.2⟩
      invFun := fun y => ⟨y.1, by
        have hy := y.2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def] at hy
        simpa [P, sub_eq_zero] using hy⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact card_roots_X_pow_sub_X p N hN

theorem card_fqSubfield (p d m : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Fintype.card (FqSubfield p d m) = p ^ (d * m) := by
  rw [card_fqSubfield_eq, max_eq_right hd, max_eq_right hm]

def fqSubfieldIncl (p d m : ℕ) [Fact p.Prime] :
    FqSubfield p d 1 →+* FqSubfield p d m where
  toFun x := ⟨x.1, by
    change x.1 ^ (p ^ (max 1 d * max 1 m)) = x.1
    rw [pow_mul]
    have hx : x.1 ^ (p ^ max 1 d) = x.1 := by
      have h := x.2
      simp only [mem_fqSubfield, max_self, mul_one] at h
      exact h
    induction (max 1 m), (le_max_left 1 m) using Nat.le_induction with
    | base => simpa using hx
    | succ t _ ih => rw [pow_succ, pow_mul, ih, hx]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma fqSubfieldIncl_coe (p d m : ℕ) [Fact p.Prime] (x : FqSubfield p d 1) :
    ((fqSubfieldIncl p d m x : FqSubfield p d m) : AlgebraicClosure (ZMod p)) =
      (x : AlgebraicClosure (ZMod p)) :=
  rfl

def zmodInFq (p d m : ℕ) [Fact p.Prime] (c : ZMod p) : FqSubfield p d m :=
  ⟨algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c, by
    change (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c) ^ (p ^ (max 1 d * max 1 m)) = _
    rw [← map_pow]
    have hc : c ^ (p ^ (max 1 d * max 1 m)) = c := by
      induction (max 1 d * max 1 m),
          (Nat.mul_pos (le_max_left 1 d) (le_max_left 1 m)) using Nat.le_induction with
      | base => simp
      | succ t _ ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card c]
    rw [hc]⟩

@[simp]
lemma zmodInFq_coe (p d m : ℕ) [Fact p.Prime] (c : ZMod p) :
    ((zmodInFq p d m c : FqSubfield p d m) : AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c :=
  rfl

def zmodUnitInFq (p d m : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) : (FqSubfield p d m)ˣ :=
  Units.mk0 (zmodInFq p d m (c : ZMod p)) fun h0 =>
    c.ne_zero ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      ((congr_arg Subtype.val h0).trans (map_zero _).symm))

@[simp]
lemma zmodUnitInFq_coe (p d m : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    (((zmodUnitInFq p d m c : (FqSubfield p d m)ˣ) : FqSubfield p d m) :
      AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (c : ZMod p) :=
  rfl

def fqTrace (p d m : ℕ) [Fact p.Prime] : FqSubfield p d m →+ ZMod p :=
  (Algebra.trace (ZMod p) (FqSubfield p d m)).toAddMonoidHom

@[simp]
theorem fqTrace_eq_algebra_trace (p d m : ℕ) [Fact p.Prime] (x : FqSubfield p d m) :
    fqTrace p d m x = Algebra.trace (ZMod p) (FqSubfield p d m) x :=
  rfl

theorem algebraMap_fqTrace (p d m : ℕ) [Fact p.Prime] (x : FqSubfield p d m) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x) =
      ∑ j ∈ Finset.range (max 1 d * max 1 m), x.1 ^ (p ^ j) := by
  have hfin : ∀ (inst : Module (ZMod p) (FqSubfield p d m)),
      @Module.finrank (ZMod p) (FqSubfield p d m) _ _ inst = max 1 d * max 1 m := fun inst => by
    have hcard := @Module.card_eq_pow_finrank (ZMod p) (FqSubfield p d m) _ _ inst _ _
    rw [ZMod.card, card_fqSubfield_eq] at hcard
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) (FqSubfield p d m) x
  rw [hfin _, Nat.card_eq_fintype_card, ZMod.card] at htr
  have hsub := congr_arg (FqSubfield p d m).subtype htr
  have hcomp : (FqSubfield p d m).subtype.comp (algebraMap (ZMod p) (FqSubfield p d m)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) := Subsingleton.elim _ _
  have hmap : ((algebraMap (ZMod p) (FqSubfield p d m) (fqTrace p d m x) : FqSubfield p d m) :
      AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x) :=
    RingHom.congr_fun hcomp (fqTrace p d m x)
  rw [← hmap]
  simpa [fqTrace, map_sum, map_pow] using hsub

lemma fqTrace_mul_zmod (p d m : ℕ) [Fact p.Prime] (c : ZMod p) (x : FqSubfield p d m) :
    fqTrace p d m (zmodInFq p d m c * x) = c * fqTrace p d m x := by
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  rw [RingHom.map_mul, algebraMap_fqTrace, algebraMap_fqTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c * x.1) ^ (p ^ j) = _
  rw [mul_pow, ← map_pow]
  have hc : c ^ (p ^ j) = c := by
    cases j with
    | zero => simp
    | succ k => exact pow_char_pow_mul_eq (ZMod.pow_card c) (k + 1) (Nat.succ_pos k)
  rw [hc]

theorem fqTrace_tower {p d r m : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hdvd : r ∣ m) (x : FqSubfield p d r) (y : FqSubfield p d m) (hxy : x.1 = y.1) :
    fqTrace p d m y = ((m / r : ℕ) : ZMod p) * fqTrace p d r x := by
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  rw [map_mul, map_natCast, algebraMap_fqTrace, algebraMap_fqTrace, ← hxy]
  let d' := max 1 d
  have h1 : max 1 d * max 1 r = d' * r := by simp [d', max_eq_right hr]
  have h2 : max 1 d * max 1 m = (m / r) * (d' * r) := by
    rw [max_eq_right hm]
    calc
      d' * m = d' * (r * (m / r)) := by rw [Nat.mul_div_cancel' hdvd]
      _ = (m / r) * (d' * r) := by ring
  rw [h1, h2]
  have hperiod : ∀ t j : ℕ, x.1 ^ (p ^ (t * (d' * r) + j)) = x.1 ^ (p ^ j) := by
    intro t j
    induction t with
    | zero => simp
    | succ s ih =>
      have hexp : (s + 1) * (d' * r) + j = (s * (d' * r) + j) + d' * r := by ring
      rw [hexp, pow_add, pow_mul, ih, ← pow_mul, mul_comm (p ^ j), pow_mul]
      have hx : x.1 ^ (p ^ (d' * r)) = x.1 := by
        have h := x.2
        rw [mem_fqSubfield, h1] at h
        exact h
      rw [hx]
  have hsplit : ∀ q : ℕ,
      (∑ i ∈ Finset.range (q * (d' * r)), x.1 ^ (p ^ i)) =
        (q : AlgebraicClosure (ZMod p)) * ∑ j ∈ Finset.range (d' * r), x.1 ^ (p ^ j) := by
    intro q
    induction q with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hperiod s j
  exact hsplit (m / r)

theorem fqTrace_frob_eq {p d m : ℕ} [Fact p.Prime]
    (x y : FqSubfield p d m) (hxy : y.1 = x.1 ^ (p ^ max 1 d)) :
    fqTrace p d m y = fqTrace p d m x := by
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  have hpow : (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x)) ^
      (p ^ max 1 d) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x) := by
    rw [← map_pow, pow_char_pow_mul_eq (ZMod.pow_card _) _ (le_max_left 1 d)]
  rw [← hpow, algebraMap_fqTrace, algebraMap_fqTrace, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => by rw [hxy, ← pow_mul, ← pow_mul, mul_comm (p ^ max 1 d)]

lemma exists_fqTrace_ne_zero (p d m : ℕ) [Fact p.Prime] :
    ∃ x : FqSubfield p d m, fqTrace p d m x ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod p) (FqSubfield p d m)).1 1
  simp_rw [Algebra.traceForm_apply, one_mul, ← fqTrace_eq_algebra_trace] at htr
  by_contra hall
  push Not at hall
  exact one_ne_zero (htr hall)

def canonicalAddChar (p d m : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    (ω : F) (hω : ω ^ p = 1) : AddChar (FqSubfield p d m) F where
  toFun x := ω ^ (fqTrace p d m x).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, ZMod.val_add]
    have hmod : ∀ n : ℕ, ω ^ (n % p) = ω ^ n := fun n => by
      conv_rhs => rw [(Nat.div_add_mod n p).symm, pow_add, pow_mul, hω, one_pow, one_mul]
    rw [hmod, pow_add]

@[simp]
lemma canonicalAddChar_apply (p d m : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    (ω : F) (hω : ω ^ p = 1) (x : FqSubfield p d m) :
    canonicalAddChar p d m ω hω x = ω ^ (fqTrace p d m x).val :=
  rfl

lemma canonicalAddChar_inv (p d m : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    (ω : F) (hω : ω ^ p = 1) :
    canonicalAddChar p d m ω⁻¹ (by rw [inv_pow, hω, inv_one]) =
      (canonicalAddChar p d m ω hω)⁻¹ := by
  ext x
  rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, canonicalAddChar_apply, canonicalAddChar_apply,
    inv_pow]

lemma canonicalAddChar_ne_one (p d m : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) :
    canonicalAddChar p d m ω hω ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_fqTrace_ne_zero p d m
  let y : FqSubfield p d m := zmodInFq p d m (fqTrace p d m x)⁻¹ * x
  intro heq
  have hy := congr_arg (fun ψ : AddChar (FqSubfield p d m) F => ψ y) heq
  simp only [canonicalAddChar_apply, one_apply, y, fqTrace_mul_zmod,
    inv_mul_cancel₀ hx, ZMod.val_one, pow_one] at hy
  exact hω1 hy

def expTwoPiI (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

@[simp]
lemma expTwoPiI_pow {p : ℕ} (hp : p ≠ 0) : (expTwoPiI p) ^ p = 1 := by
  rw [expTwoPiI, ← Complex.exp_nat_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmul : (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I := by
    field_simp [hpC]
  rw [hmul, Complex.exp_two_pi_mul_I]

lemma expTwoPiI_ne_one {p : ℕ} (hp : 1 < p) : expTwoPiI p ≠ 1 := by
  rw [expTwoPiI, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (p : ℂ)⁻¹ = (k : ℂ) :=
    mul_right_cancel₀ hpi (by simpa [div_eq_inv_mul] using hk)
  have h2 : (1 : ℂ) = (k : ℂ) * (p : ℂ) := by rw [← h1, inv_mul_cancel₀ hpC]
  have h3 : (1 : ℤ) = k * (p : ℤ) := by exact_mod_cast h2
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hp_le : p ≤ 1 := by
    have := Int.le_of_dvd zero_lt_one hdvd
    omega
  omega

@[simp]
lemma star_expTwoPiI (p : ℕ) : star (expTwoPiI p) = (expTwoPiI p)⁻¹ := by
  rw [expTwoPiI, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma hyperKloostermanSum_mulShift {R S : Type*} [CommRing R] [Fintype Rˣ]
    [CommSemiring S] (ψ : AddChar R S) (c : Rˣ) (n : ℕ) (b : Rˣ) :
    AddChar.hyperKloostermanSum (ψ.mulShift (c : R)) n b =
      AddChar.hyperKloostermanSum ψ n (c ^ n * b) := by
  classical
  rw [AddChar.hyperKloostermanSum_def, AddChar.hyperKloostermanSum_def]
  refine Finset.sum_bij (fun u _ i => c * u i) (fun u hu => ?_)
    (fun _ _ _ _ h => funext fun i => mul_left_cancel (congr_fun h i))
    (fun v hv => ?_) (fun u _ => by simp only [AddChar.mulShift_apply, Finset.mul_sum,
      Units.val_mul])
  · rw [Units.mem_hyperbolaFinset] at hu ⊢
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu]
  · rw [Units.mem_hyperbolaFinset] at hv
    refine ⟨fun i => c⁻¹ * v i, ?_, funext fun i => mul_inv_cancel_left c (v i)⟩
    rw [Units.mem_hyperbolaFinset, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hv, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]

theorem exists_canonical_hyperKloostermanSum {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (n : ℕ) (a : Eˣ) :
    ∃ (p d : ℕ) (hp : Fact p.Prime), 1 ≤ d ∧ Fintype.card E = p ^ d ∧
      ∃ a₀ : (FqSubfield p d 1)ˣ,
        AddChar.hyperKloostermanSum ψ n a =
          AddChar.hyperKloostermanSum
            (canonicalAddChar p d 1 (expTwoPiI p) (expTwoPiI_pow hp.out.ne_zero)) n a₀ := by
  classical
  obtain ⟨p, _, d, hp_prime, hcard⟩ := FiniteField.card' E
  have hp : Fact p.Prime := ⟨hp_prime⟩
  have hd : 1 ≤ (d : ℕ) := d.pos
  let e : E ≃+* FqSubfield p (d : ℕ) 1 :=
    FiniteField.ringEquivOfCardEq (by rw [hcard, card_fqSubfield p d 1 hd le_rfl, mul_one])
  let ψ' : AddChar (FqSubfield p (d : ℕ) 1) ℂ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  have hψ_eq : ψ = ψ'.compAddMonoidHom e.toAddMonoidHom := by ext x; simp [ψ']
  have hψ'_ne : ψ' ≠ 1 := fun h1 => hψ (by rw [hψ_eq, h1]; ext x; simp)
  let ψ₀ := canonicalAddChar p (d : ℕ) 1 (expTwoPiI p) (expTwoPiI_pow hp_prime.ne_zero)
  have hψ₀_ne : ψ₀ ≠ 1 := canonicalAddChar_ne_one p (d : ℕ) 1
    (expTwoPiI_pow hp_prime.ne_zero) (expTwoPiI_ne_one hp_prime.one_lt)
  have hshift_bij : Function.Bijective (fun c : FqSubfield p (d : ℕ) 1 => ψ₀.mulShift c) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ₀_ne),
       AddChar.card_eq.symm⟩
  obtain ⟨c, hc⟩ := hshift_bij.2 ψ'
  have hc0 : c ≠ 0 := fun h0 => by
    subst h0; dsimp only at hc; rw [AddChar.mulShift_zero] at hc; exact hψ'_ne hc.symm
  let cu : (FqSubfield p (d : ℕ) 1)ˣ := Units.mk0 c hc0
  refine ⟨p, (d : ℕ), hp, hd, hcard, cu ^ n * Units.mapEquiv e.toMulEquiv a, ?_⟩
  rw [hψ_eq, AddChar.hyperKloostermanSum_ringEquiv e ψ' n a, ← hc]
  exact hyperKloostermanSum_mulShift ψ₀ cu n (Units.mapEquiv e.toMulEquiv a)

end CanonicalFiniteField

section CyclotomicTraceBridge

private lemma exists_end_eigenvalues_trace_pow {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_hdim : Module.finrank K V = n) (f : Module.End K V),
      ∃ β : Fin n → K, ∀ m : ℕ, 1 ≤ m →
        LinearMap.trace K V (f ^ m) = ∑ r : Fin n, (β r) ^ m := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hdim f
    refine ⟨Fin.elim0, fun m _ => ?_⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    have h0 : f ^ m = 0 := LinearMap.ext fun v => Subsingleton.elim _ _
    simp [h0]
  | succ k ih =>
    intro V _ _ _ hdim f
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.succ_pos k)
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ₀
    have hfv : f v = μ₀ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    let L : Submodule K V := K ∙ v
    obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
    let e : (L × W) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl L W hLW
    let T : Module.End K (L × W) := e.symm.conj f
    let inl : L →ₗ[K] L × W := LinearMap.inl K L W
    let inr : W →ₗ[K] L × W := LinearMap.inr K L W
    let fst : L × W →ₗ[K] L := LinearMap.fst K L W
    let snd : L × W →ₗ[K] W := LinearMap.snd K L W
    have hT_inl : ∀ x : L, T (inl x) = inl (μ₀ • x) := by
      intro x
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
      have hfx : f x.1 = μ₀ • x.1 := by rw [← ha, map_smul, hfv, smul_comm]
      have h1 : f (e (inl x)) = e (inl (μ₀ • x)) := by
        have he_inl : ∀ y : L, e (inl y) = y.1 := fun y => by
          change (L.subtype.coprod W.subtype) (y, 0) = y.1
          simp
        rw [he_inl, he_inl, hfx, SetLike.val_smul]
      simpa [T, LinearEquiv.conj_apply] using congr_arg e.symm h1
    have hbot : ∀ x : L, snd (T (inl x)) = 0 := fun x => by
      rw [hT_inl]; simp [snd, inl]
    let T₁ : Module.End K L := fst.comp (T.comp inl)
    let T₂ : Module.End K W := snd.comp (T.comp inr)
    have hT₁_eq : T₁ = μ₀ • (1 : Module.End K L) := by
      ext x
      change (fst (T (inl x)) : V) = (μ₀ • x : L).1
      rw [hT_inl]; simp [fst, inl]
    have hdecomp : ∀ g : Module.End K (L × W),
        g = inl.comp (fst.comp g) + inr.comp (snd.comp g) := fun g => by
      ext ⟨x, y⟩ <;> simp [inl, inr, fst, snd]
    have hxy_decomp : ∀ z : L × W, z = inl (fst z) + inr (snd z) := fun ⟨x, y⟩ => by
      simp [inl, inr, fst, snd]
    have hpow_blocks : ∀ m : ℕ,
        (∀ x : L, snd ((T ^ m) (inl x)) = 0) ∧
        fst.comp ((T ^ m).comp inl) = T₁ ^ m ∧
        snd.comp ((T ^ m).comp inr) = T₂ ^ m := by
      intro m
      induction m with
      | zero =>
        exact ⟨fun x => by simp [snd, inl],
          by ext x; simp [fst, inl], by ext y; simp [snd, inr]⟩
      | succ s ihs =>
        have hstep : ∀ z : L × W, (T ^ (s + 1)) z = T ((T ^ s) z) := fun z => by
          rw [pow_succ', mul_apply_eq_comp]
        have hT_z : ∀ z : L × W, T z = T (inl (fst z)) + T (inr (snd z)) := fun z => by
          conv_lhs => rw [hxy_decomp z, map_add]
        refine ⟨fun x => ?_, ?_, ?_⟩
        · rw [hstep, hT_z, map_add, ihs.1 x, map_zero, map_zero, map_zero, add_zero, hbot]
        · ext x
          change (fst ((T ^ (s + 1)) (inl x)) : V) = ((T₁ ^ (s + 1)) x : L).1
          rw [hstep, hT_z, map_add, ihs.1 x, map_zero, map_zero, map_zero, add_zero, pow_succ',
            mul_apply_eq_comp, ← ihs.2.1]
          rfl
        · ext y
          change (snd ((T ^ (s + 1)) (inr y)) : V) = ((T₂ ^ (s + 1)) y : W).1
          rw [hstep, hT_z, map_add, hbot, zero_add, pow_succ', mul_apply_eq_comp, ← ihs.2.2]
          rfl
    have hdimL : Module.finrank K L = 1 := finrank_span_singleton hv0
    have hdimW : Module.finrank K W = k := by
      have := Submodule.finrank_add_eq_of_isCompl hLW; omega
    obtain ⟨β', hβ'⟩ := ih W hdimW T₂
    refine ⟨Fin.cons μ₀ β', fun m hm => ?_⟩
    have hconj : ∀ m : ℕ, T ^ m = e.symm.conj (f ^ m) := by
      intro m
      induction m with
      | zero =>
        change (1 : Module.End K (L × W)) = e.symm.conj 1
        ext ⟨x, y⟩ <;> simp [LinearEquiv.conj_apply]
      | succ s ihs =>
        rw [pow_succ', pow_succ', ihs, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
        exact (LinearEquiv.conj_comp e.symm (f ^ s) f).symm
    have htr_conj : LinearMap.trace K V (f ^ m) = LinearMap.trace K (L × W) (T ^ m) := by
      rw [hconj m, LinearMap.trace_conj']
    have htr_split : LinearMap.trace K (L × W) (T ^ m) =
        LinearMap.trace K L (fst.comp ((T ^ m).comp inl)) +
        LinearMap.trace K W (snd.comp ((T ^ m).comp inr)) := by
      conv_lhs => rw [hdecomp (T ^ m)]
      rw [map_add, LinearMap.trace_comp_comm' (fst.comp (T ^ m)) inl,
        LinearMap.trace_comp_comm' (snd.comp (T ^ m)) inr, LinearMap.comp_assoc,
        LinearMap.comp_assoc]
    rw [htr_conj, htr_split, (hpow_blocks m).2.1, (hpow_blocks m).2.2, hβ' m hm, hT₁_eq,
      smul_pow, one_pow, map_smul, Module.End.one_eq_id, LinearMap.trace_id, hdimL, smul_eq_mul,
      Nat.cast_one, mul_one, Fin.sum_univ_succ]
    simp

private lemma exists_matrix_eigenvalues_trace_pow {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) K) :
    ∃ β : Fin n → K, ∀ m : ℕ, 1 ≤ m → Matrix.trace (M₀ ^ m) = ∑ r : Fin n, (β r) ^ m := by
  obtain ⟨β, hβ⟩ := exists_end_eigenvalues_trace_pow n (Fin n → K)
    (Module.finrank_fin_fun K) (Matrix.toLin' M₀)
  refine ⟨β, fun m hm => by rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow]; exact hβ m hm⟩

private lemma coeff_X_mul_derivative_eq {R : Type*} [CommSemiring R] (F : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative F) =
      (k : R) * PowerSeries.coeff k F := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm, Nat.cast_succ]

private lemma X_mul_derivative_one_sub_C_mul_X {R : Type*} [CommRing R] (β : R) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C β * PowerSeries.X) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else β ^ m) *
        (1 - PowerSeries.C β * PowerSeries.X) := by
  ext k
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [coeff_X_mul_derivative_eq, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    conv_rhs =>
      rw [neg_mul, map_neg, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
        mul_comm (PowerSeries.mk _) (PowerSeries.C β * PowerSeries.X), mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ', sub_self, neg_zero, mul_zero,
        Nat.succ_inj]

private lemma powerSeries_eq_of_X_mul_derivative {K : Type*} [Field K] [CharZero K]
    (L F₁ F₂ : PowerSeries K) (h1 : PowerSeries.constantCoeff F₁ = 1)
    (h2 : PowerSeries.constantCoeff F₂ = 1) (hL0 : PowerSeries.constantCoeff L = 0)
    (hd1 : PowerSeries.X * PowerSeries.derivative F₁ = L * F₁)
    (hd2 : PowerSeries.X * PowerSeries.derivative F₂ = L * F₂) :
    F₁ = F₂ := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, h2]
    | succ n =>
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : K) ≠ 0)
      rw [← coeff_X_mul_derivative_eq, ← coeff_X_mul_derivative_eq, hd1, hd2,
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hL0, zero_mul, zero_mul]
      · have hp2 : p.2 < n + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [ih p.2 hp2]

private lemma map_X_mul_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (F : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.X * PowerSeries.derivative F) =
      PowerSeries.X * PowerSeries.derivative (PowerSeries.map φ F) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_X_mul_derivative_eq, coeff_X_mul_derivative_eq,
    map_mul, map_natCast, PowerSeries.coeff_map]

private def expNegCoeffField {K : Type*} [Field K] (s : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    -(((n + 1 : ℕ) : K)⁻¹ * ∑ j : Fin (n + 1), s (j.1 + 1) * expNegCoeffField s (n - j.1))
termination_by n => n

private lemma expNegCoeffField_series {K : Type*} [Field K] [CharZero K] (s : ℕ → K) :
    PowerSeries.constantCoeff (PowerSeries.mk (expNegCoeffField s)) = 1 ∧
    PowerSeries.X * PowerSeries.derivative (PowerSeries.mk (expNegCoeffField s)) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else s m) *
        PowerSeries.mk (expNegCoeffField s) := by
  constructor
  · simp [expNegCoeffField]
  · ext m
    cases m with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ r =>
      rw [coeff_X_mul_derivative_eq, PowerSeries.coeff_mk, expNegCoeffField, mul_neg,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
        neg_mul, map_neg, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
      simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => s (j + 1) * expNegCoeffField s (r - j)) (r + 1)]
      exact Finset.sum_congr rfl fun j _ => by congr 2; omega

private lemma eval_cyclotomic_prime_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] {ω : K} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) :
    (Polynomial.cyclotomic p ℚ).eval₂ (algebraMap ℚ K) ω = 0 := by
  have hmul : (Polynomial.cyclotomic p ℚ * (Polynomial.X - 1)).eval₂ (algebraMap ℚ K) ω = 0 := by
    rw [Polynomial.cyclotomic_prime_mul_X_sub_one, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_one, hω, sub_self]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω1)

theorem exists_complex_roots_of_padic_matrix_trace
    {p d n : ℕ} [Fact p.Prime] (_hd : 1 ≤ d)
    (a₀ : (FqSubfield p d 1)ˣ)
    {ω_p : ℂ_[p]} (hω_p : ω_p ^ p = 1) (hω_p1 : ω_p ≠ 1)
    {ω_c : ℂ} (hω_c : ω_c ^ p = 1) (hω_c1 : ω_c ≠ 1)
    (M₀ : Matrix (Fin n) (Fin n) ℂ_[p])
    (htrace : ∀ m : ℕ, 1 ≤ m →
      Matrix.trace (M₀ ^ m) = (-1 : ℂ_[p]) ^ (n - 1) *
        AddChar.hyperKloostermanSum (canonicalAddChar p d m ω_p hω_p) n
          (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀)) :
    ∃ α : Fin n → ℂ, ∀ m : ℕ, 1 ≤ m →
      ∑ r : Fin n, (α r) ^ m = (-1 : ℂ) ^ (n - 1) *
        AddChar.hyperKloostermanSum (canonicalAddChar p d m ω_c hω_c) n
          (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀) := by
  have hirr : Fact (Irreducible (Polynomial.cyclotomic p ℚ)) :=
    ⟨Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos⟩
  let Kp := AdjoinRoot (Polynomial.cyclotomic p ℚ)
  have hcharKp : CharZero Kp :=
    charZero_of_injective_algebraMap (algebraMap ℚ Kp).injective
  let ζ : Kp := AdjoinRoot.root (Polynomial.cyclotomic p ℚ)
  have hζ_pow : ζ ^ p = 1 := by
    have h0 : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ) = 0 :=
      AdjoinRoot.eval₂_root (Polynomial.cyclotomic p ℚ)
    have hmul : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ * (Polynomial.X - 1)) = 0 := by
      rw [map_mul, h0, zero_mul]
    rw [Polynomial.cyclotomic_prime_mul_X_sub_one, map_sub, map_pow, map_one,
      Polynomial.aeval_X] at hmul
    exact sub_eq_zero.mp hmul
  let ι_p : Kp →+* ℂ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℂ_[p]) ω_p (eval_cyclotomic_prime_eq_zero hω_p hω_p1)
  let ι_c : Kp →+* ℂ :=
    AdjoinRoot.lift (algebraMap ℚ ℂ) ω_c (eval_cyclotomic_prime_eq_zero hω_c hω_c1)
  have hι_p_ζ : ι_p ζ = ω_p := AdjoinRoot.lift_root _
  have hι_c_ζ : ι_c ζ = ω_c := AdjoinRoot.lift_root _
  let s : ℕ → Kp := fun m =>
    (-1 : Kp) ^ (n - 1) *
      AddChar.hyperKloostermanSum (canonicalAddChar p d m ζ hζ_pow) n
        (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀)
  have hs_map : ∀ {F : Type} [Field F] (ι : Kp →+* F) {ω : F} (hω : ω ^ p = 1)
      (hιω : ι ζ = ω) (m : ℕ),
      ι (s m) = (-1 : F) ^ (n - 1) *
        AddChar.hyperKloostermanSum (canonicalAddChar p d m ω hω) n
          (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀) := by
    intro F _ ι ω hω hιω m
    simp only [s, map_mul, map_pow, map_neg, map_one, RingHom.map_hyperKloostermanSum]
    congr 1
    have hchar : ι.toMonoidHom.compAddChar (canonicalAddChar p d m ζ hζ_pow) =
        canonicalAddChar p d m ω hω := by ext x; simp [canonicalAddChar_apply, hιω]
    rw [hchar]
  obtain ⟨β, hβ⟩ := exists_matrix_eigenvalues_trace_pow M₀
  let P_p : Polynomial ℂ_[p] := ∏ r : Fin n, (1 - Polynomial.C (β r) * Polynomial.X)
  have hPp_deg : P_p.natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∀ r ∈ (Finset.univ : Finset (Fin n)),
        (1 - Polynomial.C (β r) * Polynomial.X).natDegree ≤ 1 := fun r _ =>
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Finset.sum_le_sum hle).trans (by simp)
  have hPp_coe : (P_p : PowerSeries ℂ_[p]) =
      ∏ r : Fin n, (1 - PowerSeries.C (β r) * PowerSeries.X) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    exact Finset.prod_congr rfl fun _ _ => by simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have hPp_deriv : PowerSeries.X * PowerSeries.derivative (P_p : PowerSeries ℂ_[p]) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ι_p (s m)) * (P_p : PowerSeries ℂ_[p]) := by
    rw [hPp_coe, X_mul_derivative_prod_eq Finset.univ
      (fun r : Fin n => 1 - PowerSeries.C (β r) * PowerSeries.X)
      (fun r : Fin n => -(PowerSeries.mk fun m => if m = 0 then 0 else (β r) ^ m))
      (fun r _ => X_mul_derivative_one_sub_C_mul_X (β r))]
    congr 1; ext m
    simp only [map_sum, map_neg, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_neg_distrib]
      rw [neg_inj, ← hβ (r + 1) (Nat.succ_pos r), htrace (r + 1) (Nat.succ_pos r),
        hs_map ι_p hω_p hι_p_ζ (r + 1)]
  let F₀ : PowerSeries Kp := PowerSeries.mk (expNegCoeffField s)
  have ⟨hF₀_0, hF₀_deriv⟩ := expNegCoeffField_series s
  have hmap_eq : PowerSeries.map ι_p F₀ = (P_p : PowerSeries ℂ_[p]) := by
    refine powerSeries_eq_of_X_mul_derivative
      (-(PowerSeries.mk fun m => if m = 0 then 0 else ι_p (s m))) _ _
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hF₀_0, map_one])
      (by rw [hPp_coe, map_prod]; exact Finset.prod_eq_one fun _ _ => by simp)
      (by simp) ?_ hPp_deriv
    have hm := congr_arg (PowerSeries.map ι_p) hF₀_deriv
    rw [map_X_mul_derivative, map_mul, map_neg] at hm
    rw [hm]; congr 2; ext m
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]; split_ifs <;> simp
  have hF₀_zero : ∀ k > n, PowerSeries.coeff k F₀ = 0 := fun k hk =>
    ι_p.injective (by
      rw [map_zero, ← PowerSeries.coeff_map, hmap_eq, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPp_deg hk)])
  let P₀ : Polynomial Kp := PowerSeries.trunc (n + 1) F₀
  let P_c : Polynomial ℂ := P₀.map ι_c
  have hPc_coe : (P_c : PowerSeries ℂ) = PowerSeries.map ι_c F₀ := by
    ext k
    rw [Polynomial.coeff_coe, Polynomial.coeff_map, PowerSeries.coeff_trunc, PowerSeries.coeff_map]
    split_ifs with hlt
    · rfl
    · rw [hF₀_zero k (by omega), map_zero]
  have hPc_0 : P_c.coeff 0 = 1 := by
    have h := congr_arg (PowerSeries.coeff 0) hPc_coe
    rw [Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hF₀_0, map_one] at h
    exact h
  have hPc_deg : P_c.natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun k hk => by
        rw [PowerSeries.coeff_trunc, ite_eq_right]
        intro h; omega)
  have hPc_ne : P_c ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hPc_0; exact zero_ne_one hPc_0
  have hsplit := IsAlgClosed.splits P_c
  have hroot_ne : ∀ r ∈ P_c.roots, r ≠ 0 := fun r hr hr0 => by
    subst hr0
    have hev := (Polynomial.mem_roots hPc_ne).mp hr
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hPc_0] at hev
    exact one_ne_zero hev
  have hPc_factor : P_c = (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
    have hprod_eq : (P_c.roots.map fun r => Polynomial.X - Polynomial.C r).prod =
        (P_c.roots.map fun r => Polynomial.C (-r)).prod *
          (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      rw [← Multiset.prod_map_mul]
      refine congr_arg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
      simp only [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul,
        mul_inv_cancel₀ (hroot_ne r hr), map_neg, map_one]; ring
    have hC_prod : Polynomial.C (P_c.roots.map fun r => -r).prod =
        (P_c.roots.map fun r => Polynomial.C (-r)).prod := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    have hQ_eq : P_c = Polynomial.C (P_c.leadingCoeff * (P_c.roots.map fun r => -r).prod) *
        (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      rw [map_mul, hC_prod, mul_assoc, ← hprod_eq, ← hsplit.eq_prod_roots]
    have hev0 := congr_arg (Polynomial.eval 0) hQ_eq
    have hprod_one : ((P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).map
        (Polynomial.eval 0)).prod = 1 :=
      Multiset.prod_eq_one fun x hx => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
        simp
    rw [← Polynomial.coeff_zero_eq_eval_zero, hPc_0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, hprod_one, mul_one] at hev0
    conv_lhs => rw [hQ_eq, ← hev0, map_one, one_mul]
  let l : List ℂ := (P_c.roots.map Inv.inv).toList
  have hl_len : l.length ≤ n := by
    rw [Multiset.length_toList, Multiset.card_map, ← hsplit.natDegree_eq_card_roots]; exact hPc_deg
  let α : Fin n → ℂ := fun i => if h : i.1 < l.length then l.get ⟨i.1, h⟩ else 0
  have hPc_prod_ps : (P_c : PowerSeries ℂ) =
      ∏ r : Fin n, (1 - PowerSeries.C (α r) * PowerSeries.X) := by
    have hfin_prod : (∏ r : Fin n, (1 - PowerSeries.C (α r) * PowerSeries.X)) =
        ∏ r : Fin l.length, (1 - PowerSeries.C (l.get r) * PowerSeries.X) := by
      let g : ℕ → PowerSeries ℂ := fun j =>
        if h : j < l.length then 1 - PowerSeries.C (l.get ⟨j, h⟩) * PowerSeries.X else 1
      have hα_g : ∀ r : Fin n, 1 - PowerSeries.C (α r) * PowerSeries.X = g r.1 := fun r => by
        dsimp [α, g]; split_ifs <;> simp
      have hl_g : ∀ r : Fin l.length, 1 - PowerSeries.C (l.get r) * PowerSeries.X = g r.1 :=
        fun r => by simp [g, r.2]
      simp_rw [hα_g, hl_g, Fin.prod_univ_eq_prod_range g]
      symm
      refine Finset.prod_subset (Finset.range_mono hl_len) fun j _ hj => ?_
      have hnot : ¬ j < l.length := by simpa [Finset.mem_range] using hj
      simp [g, hnot]
    rw [hfin_prod]
    conv_lhs => rw [hPc_factor]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    have hms : (Multiset.map (Polynomial.coeToPowerSeries.ringHom ∘
        fun r : ℂ => 1 - Polynomial.C r⁻¹ * Polynomial.X) P_c.roots).prod =
        (l.map fun z : ℂ => (1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℂ)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
      congr 1
      simp only [l, Multiset.coe_toList, Multiset.map_map]
      exact Multiset.map_congr rfl fun _ _ => by simp [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [hms, ← List.prod_ofFn]
    congr 1; exact List.ext_get (by simp) fun i _ _ => by simp
  have hPc_deriv_1 : PowerSeries.X * PowerSeries.derivative (P_c : PowerSeries ℂ) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ι_c (s m)) * (P_c : PowerSeries ℂ) := by
    rw [hPc_coe]
    have hm := congr_arg (PowerSeries.map ι_c) hF₀_deriv
    rw [map_X_mul_derivative, map_mul, map_neg] at hm
    rw [hm]
    congr 2
    ext m
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hPc_deriv_2 : PowerSeries.X * PowerSeries.derivative (P_c : PowerSeries ℂ) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ∑ r : Fin n, (α r) ^ m) *
        (P_c : PowerSeries ℂ) := by
    rw [hPc_prod_ps, X_mul_derivative_prod_eq Finset.univ
      (fun r : Fin n => 1 - PowerSeries.C (α r) * PowerSeries.X)
      (fun r : Fin n => -(PowerSeries.mk fun m => if m = 0 then 0 else (α r) ^ m))
      (fun r _ => X_mul_derivative_one_sub_C_mul_X (α r))]
    congr 1; ext m
    simp only [map_sum, map_neg, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r => simp [Finset.sum_neg_distrib]
  have hPc_unit : IsUnit (P_c : PowerSeries ℂ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hPc_0]
      exact isUnit_one)
  have hL_eq : (PowerSeries.mk fun m => if m = 0 then 0 else ∑ r : Fin n, (α r) ^ m) =
      (PowerSeries.mk fun m => if m = 0 then 0 else ι_c (s m)) :=
    neg_inj.mp (hPc_unit.mul_right_cancel (hPc_deriv_2.symm.trans hPc_deriv_1))
  refine ⟨α, fun m hm => ?_⟩
  have hcoeff := congr_arg (PowerSeries.coeff m) hL_eq
  simp only [PowerSeries.coeff_mk, Nat.ne_of_gt hm, ↓reduceIte] at hcoeff
  rw [hcoeff, hs_map ι_c hω_c hι_c_ζ m]

end CyclotomicTraceBridge

end GammaDwork

end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.MomentZeta
section
-- Adapted from Deligne1977HyperKloostermanKl3PrimeBound/MomentZeta by @yanshaokai 63445203fd.

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/MomentZeta.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace GammaDwork

open scoped BigOperators

section Moments

structure X2kPt (K : Type*) [CommRing K] (n k : ℕ) where

  a : Kˣ

  u : Fin k → Fin n → Kˣ

  v : Fin k → Fin n → Kˣ
  hu : ∀ r : Fin k, ∏ i : Fin n, u r i = a
  hv : ∀ r : Fin k, ∏ i : Fin n, v r i = a

lemma X2kPt.ext {K : Type*} [CommRing K] {n k : ℕ} {x y : X2kPt K n k}
    (ha : x.a = y.a) (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  cases ha
  cases hu
  cases hv
  rfl

abbrev X2k (p d n k m : ℕ) [Fact p.Prime] :=
  X2kPt (FqSubfield p d m) n k

def X2kSum {K : Type*} [CommRing K] {n k : ℕ} (x : X2kPt K n k) : K :=
  ∑ r : Fin k, ∑ i : Fin n, ((x.u r i : K) - (x.v r i : K))

@[simp]
lemma X2kSum_def {K : Type*} [CommRing K] {n k : ℕ} (x : X2kPt K n k) :
    X2kSum x = ∑ r : Fin k, ∑ i : Fin n, ((x.u r i : K) - (x.v r i : K)) :=
  rfl

private def X2kPt.map {K L : Type*} [CommRing K] [CommRing L] {n k : ℕ}
    (φ : K →+* L) (x : X2kPt K n k) : X2kPt L n k where
  a := Units.map φ.toMonoidHom x.a
  u r i := Units.map φ.toMonoidHom (x.u r i)
  v r i := Units.map φ.toMonoidHom (x.v r i)
  hu r := by rw [← map_prod, x.hu r]
  hv r := by rw [← map_prod, x.hv r]

private lemma X2kPt.map_injective {K L : Type*} [CommRing K] [CommRing L] {n k : ℕ}
    {φ : K →+* L} (hφ : Function.Injective φ) :
    Function.Injective (X2kPt.map (n := n) (k := k) φ) := by
  intro x y h
  apply X2kPt.ext
  · exact Units.ext (hφ (congr_arg (fun t => (t.a : L)) h))
  · ext r i; exact hφ (congr_arg (fun t => (t.u r i : L)) h)
  · ext r i; exact hφ (congr_arg (fun t => (t.v r i : L)) h)

private lemma X2kSum_map {K L : Type*} [CommRing K] [CommRing L] {n k : ℕ}
    (φ : K →+* L) (x : X2kPt K n k) :
    X2kSum (x.map φ) = φ (X2kSum x) := by
  simp [X2kSum, X2kPt.map, map_sum, map_sub]

private def X2kPt.scale {K : Type*} [CommRing K] {n k : ℕ} (c : Kˣ)
    (x : X2kPt K n k) : X2kPt K n k where
  a := c ^ n * x.a
  u r i := c * x.u r i
  v r i := c * x.v r i
  hu r := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, x.hu r]
  hv r := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, x.hv r]

private lemma X2kPt.scale_mul {K : Type*} [CommRing K] {n k : ℕ} (c₁ c₂ : Kˣ)
    (x : X2kPt K n k) : (x.scale c₂).scale c₁ = x.scale (c₁ * c₂) := by
  apply X2kPt.ext
  · simp [X2kPt.scale, mul_pow, mul_assoc]
  · ext r i; simp [X2kPt.scale, mul_assoc]
  · ext r i; simp [X2kPt.scale, mul_assoc]

private lemma X2kPt.scale_one {K : Type*} [CommRing K] {n k : ℕ} (x : X2kPt K n k) :
    x.scale 1 = x := by
  apply X2kPt.ext
  · simp [X2kPt.scale]
  · ext r i; simp [X2kPt.scale]
  · ext r i; simp [X2kPt.scale]

private lemma X2kPt.map_scale {K L : Type*} [CommRing K] [CommRing L] {n k : ℕ}
    (φ : K →+* L) (c : Kˣ) (x : X2kPt K n k) :
    (x.scale c).map φ = (x.map φ).scale (Units.map φ.toMonoidHom c) := by
  apply X2kPt.ext
  · simp [X2kPt.map, X2kPt.scale, map_mul, map_pow]
  · ext r i; simp [X2kPt.map, X2kPt.scale, map_mul]
  · ext r i; simp [X2kPt.map, X2kPt.scale, map_mul]

private lemma X2kSum_scale {K : Type*} [CommRing K] {n k : ℕ} (c : Kˣ) (x : X2kPt K n k) :
    X2kSum (x.scale c) = (c : K) * X2kSum x := by
  simp [X2kSum, X2kPt.scale, Finset.mul_sum, mul_sub]

private def x2kEmbed {K : Type*} [CommRing K] (n k : ℕ) :
    X2kPt K n k → Kˣ × (Fin k → Fin n → Kˣ) × (Fin k → Fin n → Kˣ) :=
  fun x => (x.a, x.u, x.v)

private lemma x2kEmbed_injective {K : Type*} [CommRing K] (n k : ℕ) :
    Function.Injective (x2kEmbed (K := K) n k) := by
  intro x y h
  apply X2kPt.ext
  · exact congr_arg Prod.fst h
  · exact congr_arg (fun t => t.2.1) h
  · exact congr_arg (fun t => t.2.2) h

instance instFiniteX2kPt {K : Type*} [CommRing K] [Finite Kˣ] (n k : ℕ) :
    Finite (X2kPt K n k) :=
  Finite.of_injective (fun x : X2kPt K n k => (x.a, x.u, x.v)) fun x y h => by
    apply X2kPt.ext
    · exact congr_arg Prod.fst h
    · exact congr_arg (fun t => t.2.1) h
    · exact congr_arg (fun t => t.2.2) h

noncomputable instance instFintypeX2k (p d n k m : ℕ) [Fact p.Prime] :
    Fintype (X2k p d n k m) :=
  Fintype.ofFinite _

def hyperKloostermanMoment (p d n k m : ℕ) [Fact p.Prime] : ℤ := by
  classical
  exact if m = 0 then 0
    else
      ((Finset.univ.filter fun x : X2k p d n k m =>
          fqTrace p d m (X2kSum x) = 0).card : ℤ) -
      ((Finset.univ.filter fun x : X2k p d n k m =>
          fqTrace p d m (X2kSum x) = 1).card : ℤ)

@[simp]
lemma hyperKloostermanMoment_zero (p d n k : ℕ) [Fact p.Prime] :
    hyperKloostermanMoment p d n k 0 = 0 := by
  simp [hyperKloostermanMoment]

private lemma sum_zmod_units_pow_eq_neg_one {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) :
    (∑ t ∈ Finset.univ.erase (0 : ZMod p), ω ^ t.val) = -1 := by
  have hall : (∑ t : ZMod p, ω ^ t.val) = 0 := by
    have heq : (∑ t : ZMod p, ω ^ t.val) = ∑ j ∈ Finset.range p, ω ^ j :=
      Finset.sum_bij (fun t _ => t.val) (fun t _ => Finset.mem_range.mpr t.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective p h)
        (fun j hj => ⟨(j : ZMod p), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    rw [heq]
    have hmul := geom_sum_mul ω p
    rw [hω, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), ZMod.val_zero, pow_zero] at hall
  exact eq_neg_of_add_eq_zero_right hall

private lemma sum_X2k_canonicalAddChar_eq_moment {p d n k m : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) (hm : 1 ≤ m) :
    (∑ x : X2k p d n k m, canonicalAddChar p d m ω hω (X2kSum x)) =
      (hyperKloostermanMoment p d n k m : F) := by
  classical
  have hgroup : (∑ x : X2k p d n k m, canonicalAddChar p d m ω hω (X2kSum x)) =
      ∑ t : ZMod p,
        ((Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t).card : F) *
          ω ^ t.val := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x : X2k p d n k m => fqTrace p d m (X2kSum x)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hconst : (∑ x ∈ Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t,
        canonicalAddChar p d m ω hω (X2kSum x)) =
        ∑ _x ∈ Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t,
          ω ^ t.val :=
      Finset.sum_congr rfl fun x hx => by
        rw [canonicalAddChar_apply, (Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hgroup, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    ZMod.val_zero, pow_zero, mul_one]
  have hfiber : ∀ t : ZMod p, t ≠ 0 →
      (Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t).card =
      (Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = 1).card := by
    intro t ht
    let tu : (ZMod p)ˣ := Units.mk0 t ht
    let cu : (FqSubfield p d m)ˣ := zmodUnitInFq p d m tu
    have hcu_val : (cu : FqSubfield p d m) = zmodInFq p d m t :=
      Subtype.ext (zmodUnitInFq_coe p d m tu)
    have hcu_inv : ((cu⁻¹ : (FqSubfield p d m)ˣ) : FqSubfield p d m) = zmodInFq p d m t⁻¹ := by
      have h1 : (cu : FqSubfield p d m) *
          ((cu⁻¹ : (FqSubfield p d m)ˣ) : FqSubfield p d m) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (cu : FqSubfield p d m) * zmodInFq p d m t⁻¹ = 1 := by
        apply Subtype.ext
        rw [Subfield.coe_mul, zmodUnitInFq_coe, zmodInFq_coe, Subfield.coe_one, ← map_mul]
        change algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (t * t⁻¹) = 1
        rw [mul_inv_cancel₀ ht, map_one]
      exact mul_left_cancel₀ cu.ne_zero (h1.trans h2.symm)
    refine Finset.card_bij (fun x _ => x.scale cu⁻¹) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => by
        have h' := congr_arg (X2kPt.scale cu) h
        simpa [X2kPt.scale_mul, X2kPt.scale_one] using h')
      (fun y hy => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [X2kSum_scale, hcu_inv, fqTrace_mul_zmod, hx, inv_mul_cancel₀ ht]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y.scale cu, ?_, by rw [X2kPt.scale_mul, inv_mul_cancel, X2kPt.scale_one]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [X2kSum_scale, hcu_val, fqTrace_mul_zmod, hy, mul_one]
  have hsum_nz :
      (∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ((Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = t).card : F) *
          ω ^ t.val) =
      ((Finset.univ.filter fun x : X2k p d n k m => fqTrace p d m (X2kSum x) = 1).card : F) *
        ∑ t ∈ Finset.univ.erase (0 : ZMod p), ω ^ t.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [hfiber t (Finset.mem_erase.mp ht).1]
  rw [hsum_nz, sum_zmod_units_pow_eq_neg_one hω hω1, mul_neg_one, ← sub_eq_add_neg]
  simp only [hyperKloostermanMoment, Nat.ne_of_gt hm, ↓reduceIte, Int.cast_sub, Int.cast_natCast]

theorem sum_hyperKloostermanSum_pow_eq_moment {p d n k m : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) (hm : 1 ≤ m) :
    ∑ a : (FqSubfield p d m)ˣ,
      (AddChar.hyperKloostermanSum (canonicalAddChar p d m ω hω) n a) ^ k *
      (AddChar.hyperKloostermanSum (canonicalAddChar p d m ω⁻¹ (by simp [hω])) n a) ^ k =
    (hyperKloostermanMoment p d n k m : F) := by
  classical
  let K := FqSubfield p d m
  let ψ : AddChar K F := canonicalAddChar p d m ω hω
  let ψi : AddChar K F := canonicalAddChar p d m ω⁻¹ (by simp [hω])
  have hψi : ∀ x : K, ψi x = ψ (-x) := fun x => by
    have hinv : ψi = ψ⁻¹ := canonicalAddChar_inv p d m ω hω
    rw [hinv, AddChar.inv_apply, ψ.map_neg_eq_inv]
  have ha_expand : ∀ a : Kˣ,
      (AddChar.hyperKloostermanSum ψ n a) ^ k * (AddChar.hyperKloostermanSum ψi n a) ^ k =
      ∑ puv ∈ (Fintype.piFinset fun _ : Fin k => Units.hyperbolaFinset n a) ×ˢ
          (Fintype.piFinset fun _ : Fin k => Units.hyperbolaFinset n a),
        ψ (∑ r : Fin k, ∑ i : Fin n, ((puv.1 r i : K) - (puv.2 r i : K))) := by
    intro a
    have hpow : ∀ S : F, S ^ k = ∏ _r : Fin k, S := fun S => by simp
    rw [AddChar.hyperKloostermanSum_def, AddChar.hyperKloostermanSum_def, hpow, hpow,
      Finset.prod_univ_sum, Finset.prod_univ_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun puv _ => ?_
    have hψ_sum : ∀ (s : Finset (Fin k)) (g : Fin k → K),
        ψ (∑ r ∈ s, g r) = ∏ r ∈ s, ψ (g r) := fun s g =>
      Finset.induction_on s (by simp) fun r s hr ih => by
        rw [Finset.sum_insert hr, Finset.prod_insert hr, ψ.map_add_eq_mul, ih]
    rw [← Finset.prod_mul_distrib, hψ_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hψi, ← ψ.map_add_eq_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ => (sub_eq_add_neg _ _).symm
  rw [Finset.sum_congr rfl fun a _ => ha_expand a]
  rw [← sum_X2k_canonicalAddChar_eq_moment hω hω1 hm]
  trans ∑ s ∈ (Finset.univ : Finset Kˣ).sigma (fun a =>
      (Fintype.piFinset fun _ : Fin k => Units.hyperbolaFinset n a) ×ˢ
        (Fintype.piFinset fun _ : Fin k => Units.hyperbolaFinset n a)),
      ψ (∑ r : Fin k, ∑ i : Fin n, ((s.2.1 r i : K) - (s.2.2 r i : K)))
  · symm; exact Finset.sum_sigma _ _ _
  refine Finset.sum_bij
    (fun s hs => ⟨s.1, s.2.1, s.2.2,
      fun r => Units.mem_hyperbolaFinset.mp
        ((Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).1) r),
      fun r => Units.mem_hyperbolaFinset.mp
        ((Fintype.mem_piFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).2) r)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun ⟨a₁, u₁, v₁⟩ _ ⟨a₂, u₂, v₂⟩ _ h => by
      have ha : a₁ = a₂ := congr_arg X2kPt.a h
      subst ha
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (congr_arg X2kPt.u h) (congr_arg X2kPt.v h))))
    (fun x _ => ⟨⟨x.a, (x.u, x.v)⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun r => Units.mem_hyperbolaFinset.mpr (x.hu r),
         Fintype.mem_piFinset.mpr fun r => Units.mem_hyperbolaFinset.mpr (x.hv r)⟩⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma moment_real_eq_sum_norm_pow {p d n k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (hyperKloostermanMoment p d n k m : ℝ) =
      ∑ a : (FqSubfield p d m)ˣ,
        ‖AddChar.hyperKloostermanSum
          (canonicalAddChar p d m (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)) n
          a‖ ^ (2 * k) := by
  have hp : p.Prime := Fact.out
  have hω := expTwoPiI_pow hp.ne_zero
  have hC := sum_hyperKloostermanSum_pow_eq_moment (p := p) (d := d) (n := n) (k := k) (m := m)
    (F := ℂ) hω (expTwoPiI_ne_one hp.one_lt) hm
  have hterm : ∀ a : (FqSubfield p d m)ˣ,
      (AddChar.hyperKloostermanSum (canonicalAddChar p d m (expTwoPiI p) hω) n a) ^ k *
      (AddChar.hyperKloostermanSum (canonicalAddChar p d m (expTwoPiI p)⁻¹ (by simp [hω])) n a) ^
        k =
      ((‖AddChar.hyperKloostermanSum (canonicalAddChar p d m (expTwoPiI p) hω) n a‖ ^
        (2 * k) : ℝ) : ℂ) := by
    intro a
    rw [canonicalAddChar_inv p d m (expTwoPiI p) hω, ← AddChar.star_hyperKloostermanSum,
      ← mul_pow, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rw [← pow_mul]
  simp_rw [hterm] at hC
  rw [← Complex.ofReal_sum, ← Complex.ofReal_intCast] at hC
  exact (Complex.ofReal_injective hC).symm

theorem hyperKloostermanMoment_nonneg (p d n k m : ℕ) [Fact p.Prime] :
    0 ≤ hyperKloostermanMoment p d n k m := by
  cases m with
  | zero => simp
  | succ r =>
    have hR : (0 : ℝ) ≤ (hyperKloostermanMoment p d n k (r + 1) : ℝ) := by
      rw [moment_real_eq_sum_norm_pow (Nat.succ_pos r)]
      exact Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    exact_mod_cast hR

theorem norm_hyperKloostermanSum_pow_le_moment {p d n k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (a₀ : (FqSubfield p d 1)ˣ) :
    ‖AddChar.hyperKloostermanSum
        (canonicalAddChar p d m (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)) n
        (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀)‖ ^ (2 * k) ≤
      (hyperKloostermanMoment p d n k m : ℝ) := by
  rw [moment_real_eq_sum_norm_pow hm]
  exact Finset.single_le_sum (f := fun a : (FqSubfield p d m)ˣ =>
      ‖AddChar.hyperKloostermanSum
        (canonicalAddChar p d m (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)) n
        a‖ ^ (2 * k))
    (fun _ _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ _)

theorem hyperKloostermanMoment_le {p d n k m : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    hyperKloostermanMoment p d n k m ≤ ((p ^ d : ℤ) ^ (1 + 2 * k * n)) ^ m := by
  classical
  cases m with
  | zero => simp
  | succ r =>
    simp only [hyperKloostermanMoment, Nat.succ_ne_zero, ↓reduceIte]
    have hsub : ((Finset.univ.filter fun x : X2k p d n k (r + 1) =>
        fqTrace p d (r + 1) (X2kSum x) = 0).card : ℤ) -
      ((Finset.univ.filter fun x : X2k p d n k (r + 1) =>
        fqTrace p d (r + 1) (X2kSum x) = 1).card : ℤ) ≤
      (Fintype.card (X2k p d n k (r + 1)) : ℤ) := by
      have hle : (Finset.univ.filter fun x : X2k p d n k (r + 1) =>
          fqTrace p d (r + 1) (X2kSum x) = 0).card ≤ Fintype.card (X2k p d n k (r + 1)) :=
        Finset.card_filter_le _ _
      linarith [Nat.cast_le (α := ℤ).mpr hle,
        Nat.cast_nonneg (α := ℤ) (Finset.univ.filter fun x : X2k p d n k (r + 1) =>
          fqTrace p d (r + 1) (X2kSum x) = 1).card]
    refine hsub.trans ?_
    have hu_le : Fintype.card (FqSubfield p d (r + 1))ˣ ≤ p ^ (d * (r + 1)) := by
      rw [← card_fqSubfield p d (r + 1) hd (Nat.succ_pos r)]
      exact Fintype.card_le_of_injective Units.val Units.val_injective
    have hcard_x2k : Fintype.card (X2k p d n k (r + 1)) ≤
        ((p ^ d) ^ (1 + 2 * k * n)) ^ (r + 1) := by
      calc
        Fintype.card (X2k p d n k (r + 1))
          ≤ Fintype.card ((FqSubfield p d (r + 1))ˣ ×
              (Fin k → Fin n → (FqSubfield p d (r + 1))ˣ) ×
              (Fin k → Fin n → (FqSubfield p d (r + 1))ˣ)) :=
            Fintype.card_le_of_injective _ (x2kEmbed_injective (K := FqSubfield p d (r + 1)) n k)
        _ = Fintype.card (FqSubfield p d (r + 1))ˣ ^ (1 + 2 * k * n) := by
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
            rw [← pow_add, ← pow_mul, ← pow_succ']
            congr 1; ring
        _ ≤ (p ^ (d * (r + 1))) ^ (1 + 2 * k * n) := Nat.pow_le_pow_left hu_le _
        _ = ((p ^ d) ^ (1 + 2 * k * n)) ^ (r + 1) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    exact_mod_cast hcard_x2k

end Moments

section EulerApprox

private def frobRingHom (p d : ℕ) [Fact p.Prime] :
    AlgebraicClosure (ZMod p) →+* AlgebraicClosure (ZMod p) :=
  iterateFrobenius (AlgebraicClosure (ZMod p)) p (max 1 d)

private lemma frobX2k_iterate_map (p d n k m : ℕ) [Fact p.Prime]
    (x : X2kPt (AlgebraicClosure (ZMod p)) n k) :
    (((X2kPt.map (frobRingHom p d))^[m] x).a : AlgebraicClosure (ZMod p)) =
      (x.a : AlgebraicClosure (ZMod p)) ^ ((p ^ max 1 d) ^ m) ∧
    (∀ r i, (((X2kPt.map (frobRingHom p d))^[m] x).u r i : AlgebraicClosure (ZMod p)) =
      (x.u r i : AlgebraicClosure (ZMod p)) ^ ((p ^ max 1 d) ^ m)) ∧
    (∀ r i, (((X2kPt.map (frobRingHom p d))^[m] x).v r i : AlgebraicClosure (ZMod p)) =
      (x.v r i : AlgebraicClosure (ZMod p)) ^ ((p ^ max 1 d) ^ m)) := by
  induction m with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply', pow_succ, pow_mul]
    refine ⟨?_, fun r i => ?_, fun r i => ?_⟩
    · change (((X2kPt.map (frobRingHom p d))^[t] x).a : AlgebraicClosure (ZMod p)) ^
          (p ^ max 1 d) = _
      rw [ih.1]
    · change (((X2kPt.map (frobRingHom p d))^[t] x).u r i : AlgebraicClosure (ZMod p)) ^
          (p ^ max 1 d) = _
      rw [ih.2.1 r i]
    · change (((X2kPt.map (frobRingHom p d))^[t] x).v r i : AlgebraicClosure (ZMod p)) ^
          (p ^ max 1 d) = _
      rw [ih.2.2 r i]

private lemma frobX2k_fix_iff {p d n k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (x : X2kPt (AlgebraicClosure (ZMod p)) n k) :
    (X2kPt.map (frobRingHom p d))^[m] x = x ↔
      ∃ y : X2k p d n k m, y.map (FqSubfield p d m).subtype = x := by
  have hpow_eq : (p ^ max 1 d) ^ m = p ^ (max 1 d * max 1 m) := by
    rw [← pow_mul, max_eq_right hm]
  constructor
  · intro hfix
    have hiter := frobX2k_iterate_map p d n k m x
    rw [hfix, hpow_eq] at hiter
    let mkU : ∀ u : (AlgebraicClosure (ZMod p))ˣ,
        (u : AlgebraicClosure (ZMod p)) ∈ FqSubfield p d m → (FqSubfield p d m)ˣ :=
      fun u hu => Units.mk0 ⟨u.1, hu⟩ fun h0 => u.ne_zero (congr_arg Subtype.val h0)
    refine ⟨{
      a := mkU x.a ((mem_fqSubfield).mpr hiter.1.symm)
      u := fun r i => mkU (x.u r i) ((mem_fqSubfield).mpr (hiter.2.1 r i).symm)
      v := fun r i => mkU (x.v r i) ((mem_fqSubfield).mpr (hiter.2.2 r i).symm)
      hu := fun r => by
        apply Units.ext; apply Subtype.ext
        simpa [mkU] using congr_arg Units.val (x.hu r)
      hv := fun r => by
        apply Units.ext; apply Subtype.ext
        simpa [mkU] using congr_arg Units.val (x.hv r) }, ?_⟩
    apply X2kPt.ext
    · exact Units.ext rfl
    · ext r i; rfl
    · ext r i; rfl
  · rintro ⟨y, rfl⟩
    have hiter := frobX2k_iterate_map p d n k m (y.map (FqSubfield p d m).subtype)
    apply X2kPt.ext
    · exact Units.ext (by rw [hiter.1, hpow_eq]; exact mem_fqSubfield.mp (y.a : FqSubfield p d m).2)
    · ext r i
      rw [hiter.2.1 r i, hpow_eq]; exact mem_fqSubfield.mp (y.u r i : FqSubfield p d m).2
    · ext r i
      rw [hiter.2.2 r i, hpow_eq]; exact mem_fqSubfield.mp (y.v r i : FqSubfield p d m).2

theorem exists_euler_approx_moment (p d n k : ℕ) [Fact p.Prime] (N : ℕ) :
    ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      ∀ m ∈ Finset.Icc 1 N,
        PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative G) =
          PowerSeries.coeff m (PowerSeries.mk
            (fun j => if j = 0 then 0 else hyperKloostermanMoment p d n k j) * G) := by
  classical
  let Kbar := AlgebraicClosure (ZMod p)
  let σ : X2kPt Kbar n k → X2kPt Kbar n k := X2kPt.map (frobRingHom p d)
  have hσ_inj : Function.Injective σ := X2kPt.map_injective (frobRingHom p d).injective
  let incl : ∀ m : ℕ, X2k p d n k m → X2kPt Kbar n k :=
    fun m => X2kPt.map (FqSubfield p d m).subtype
  have hincl_inj : ∀ m : ℕ, Function.Injective (incl m) :=
    fun m => X2kPt.map_injective (FqSubfield p d m).subtype.injective
  let zbar : (ZMod p)ˣ → Kbarˣ := Units.map (algebraMap (ZMod p) Kbar).toMonoidHom
  have hzbar_mul : ∀ c₁ c₂ : (ZMod p)ˣ, zbar c₁ * zbar c₂ = zbar (c₁ * c₂) :=
    fun c₁ c₂ => (map_mul (Units.map (algebraMap (ZMod p) Kbar).toMonoidHom) c₁ c₂).symm
  have hzbar_one : zbar 1 = 1 :=
    map_one (Units.map (algebraMap (ZMod p) Kbar).toMonoidHom)
  have hzbar_fix : ∀ c : (ZMod p)ˣ, Units.map (frobRingHom p d).toMonoidHom (zbar c) = zbar c :=
    fun c => Units.ext (by
      change (algebraMap (ZMod p) Kbar (c : ZMod p)) ^ (p ^ max 1 d) = _
      rw [← map_pow]
      have hc : (c : ZMod p) ^ (p ^ max 1 d) = (c : ZMod p) := by
        induction (max 1 d), (le_max_left 1 d) using Nat.le_induction with
        | base => simp
        | succ t _ ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [hc]; rfl)
  have hσ_scale : ∀ (c : (ZMod p)ˣ) (m : ℕ) (x : X2kPt Kbar n k),
      σ^[m] (x.scale (zbar c)) = (σ^[m] x).scale (zbar c) := by
    intro c m x
    induction m with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [σ, X2kPt.map_scale, hzbar_fix]
  let S_N : Finset (X2kPt Kbar n k) :=
    (Finset.Icc 1 N).biUnion fun m => Finset.univ.image (incl m)
  have hmem_SN : ∀ x : X2kPt Kbar n k, x ∈ S_N ↔ ∃ m ∈ Finset.Icc 1 N, σ^[m] x = x := by
    intro x
    simp only [S_N, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, hm, y, rfl⟩
      exact ⟨m, hm, (frobX2k_fix_iff (Finset.mem_Icc.mp hm).1 _).mpr ⟨y, rfl⟩⟩
    · rintro ⟨m, hm, hfix⟩
      obtain ⟨y, hy⟩ := (frobX2k_fix_iff (Finset.mem_Icc.mp hm).1 _).mp hfix
      exact ⟨m, hm, y, hy⟩
  let per : X2kPt Kbar n k → ℕ := fun x =>
    if hx : ∃ m : ℕ, 1 ≤ m ∧ σ^[m] x = x then Nat.find hx else 1
  have hper_pos : ∀ x, 1 ≤ per x := fun x => by
    dsimp [per]; split_ifs with hx
    · exact (Nat.find_spec hx).1
    · exact le_rfl
  have hper_congr : ∀ {x y : X2kPt Kbar n k},
      (∀ m, σ^[m] y = y ↔ σ^[m] x = x) → per y = per x := by
    intro x y hiff
    have hex : (∃ m, 1 ≤ m ∧ σ^[m] y = y) ↔ (∃ m, 1 ≤ m ∧ σ^[m] x = x) := by simp_rw [hiff]
    dsimp [per]
    by_cases hx : ∃ m, 1 ≤ m ∧ σ^[m] x = x
    · have hy := hex.mpr hx
      simp only [hy, hx, ↓reduceDIte]
      exact le_antisymm
        (Nat.find_min' hy ⟨(Nat.find_spec hx).1, (hiff _).mpr (Nat.find_spec hx).2⟩)
        (Nat.find_min' hx ⟨(Nat.find_spec hy).1, (hiff _).mp (Nat.find_spec hy).2⟩)
    · have hy : ¬ ∃ m, 1 ≤ m ∧ σ^[m] y = y := fun h => hx (hex.mp h)
      simp only [hy, hx, ↓reduceDIte]
  have hper_frob : ∀ x, per (σ x) = per x := fun x => hper_congr fun m => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']; exact hσ_inj.eq_iff
  have hper_scale : ∀ (c : (ZMod p)ˣ) (x : X2kPt Kbar n k), per (x.scale (zbar c)) = per x :=
    fun c x => hper_congr fun m => by
      rw [hσ_scale]
      exact ⟨fun h => by
        simpa [X2kPt.scale_mul, X2kPt.scale_one] using congr_arg (X2kPt.scale (zbar c)⁻¹) h,
        fun h => by rw [h]⟩
  have hper_fix : ∀ x ∈ S_N, σ^[per x] x = x := fun x hx => by
    obtain ⟨m, hm, hfix⟩ := (hmem_SN x).mp hx
    have hex : ∃ m, 1 ≤ m ∧ σ^[m] x = x := ⟨m, (Finset.mem_Icc.mp hm).1, hfix⟩
    have hpeq : per x = Nat.find hex := by simp only [per, hex, ↓reduceDIte]
    rw [hpeq]; exact (Nat.find_spec hex).2
  have hper_dvd : ∀ x ∈ S_N, ∀ m : ℕ, 1 ≤ m → (σ^[m] x = x ↔ per x ∣ m) := by
    intro x hx m hm
    obtain ⟨m₀, hm₀, hfix₀⟩ := (hmem_SN x).mp hx
    have hex : ∃ t, 1 ≤ t ∧ σ^[t] x = x := ⟨m₀, (Finset.mem_Icc.mp hm₀).1, hfix₀⟩
    have hper_eq : per x = Nat.find hex := by simp only [per, hex, ↓reduceDIte]
    have hmul_fix : ∀ q : ℕ, σ^[per x * q] x = x := by
      intro q; induction q with
      | zero => simp
      | succ s ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper_fix x hx, ih]
    constructor
    · intro hfix
      have hrem_fix : σ^[m % per x] x = x := by
        have h1 : σ^[m % per x] (σ^[per x * (m / per x)] x) = x := by
          rw [← Function.iterate_add_apply, add_comm, Nat.div_add_mod]; exact hfix
        rwa [hmul_fix] at h1
      by_contra hndvd
      have hpos : 1 ≤ m % per x :=
        Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      exact Nat.find_min hex (hper_eq ▸ Nat.mod_lt m (hper_pos x)) ⟨hpos, hrem_fix⟩
    · rintro ⟨q, rfl⟩; exact hmul_fix q
  have hSN_frob : ∀ x ∈ S_N, σ x ∈ S_N := fun x hx => by
    obtain ⟨m, hm, hfix⟩ := (hmem_SN x).mp hx
    refine (hmem_SN _).mpr ⟨m, hm, ?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]
  have hSN_scale : ∀ (c : (ZMod p)ˣ) {x}, x ∈ S_N → x.scale (zbar c) ∈ S_N := fun c x hx => by
    obtain ⟨m, hm, hfix⟩ := (hmem_SN x).mp hx
    exact (hmem_SN _).mpr ⟨m, hm, by rw [hσ_scale, hfix]⟩

  let orb : X2kPt Kbar n k → Finset (X2kPt Kbar n k) :=
    fun x => (Finset.range (per x)).image fun j => σ^[j] x
  have horb_card : ∀ x ∈ S_N, (orb x).card = per x := by
    intro x hx
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hlt_absurd : ∀ a b : ℕ, a < b → b < per x → σ^[a] x = σ^[b] x → False := by
      intro a b hab hb heq
      have hdiff : σ^[b - a] x = x := hσ_inj.iterate a (by
        rw [← Function.iterate_add_apply, add_comm, Nat.sub_add_cancel hab.le]; exact heq.symm)
      have hle := Nat.le_of_dvd (by omega) ((hper_dvd x hx (b - a) (by omega)).mp hdiff)
      omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hlt_absurd i j hlt hj hij).elim
    · rfl
    · exact (hlt_absurd j i hgt hi hij.symm).elim
  have horb_self : ∀ x, x ∈ orb x := fun x =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hper_pos x), rfl⟩
  have horb_frob_eq : ∀ x ∈ S_N, orb (σ x) = orb x := by
    intro x hx
    ext y
    simp only [orb, hper_frob, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [← Function.iterate_succ_apply]
      by_cases hlt : j + 1 < per x
      · exact ⟨j + 1, hlt, rfl⟩
      · have hjeq : j.succ = per x := by omega
        exact ⟨0, hper_pos x, by rw [hjeq, hper_fix x hx]; rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero =>
        have hpeq : (per x - 1).succ = per x := by have := hper_pos x; omega
        exact ⟨per x - 1, by have := hper_pos x; omega, by
          rw [← Function.iterate_succ_apply, hpeq, hper_fix x hx]; rfl⟩
      | succ t => exact ⟨t, by omega, by rw [← Function.iterate_succ_apply]⟩
  have horb_mem_eq : ∀ x ∈ S_N, ∀ y ∈ orb x, orb y = orb x ∧ y ∈ S_N ∧ per y = per x := by
    intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    clear hy hj
    induction j with
    | zero => exact ⟨rfl, hx, rfl⟩
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(horb_frob_eq _ ih.2.1).trans ih.1, hSN_frob _ ih.2.1, (hper_frob _).trans ih.2.2⟩

  let baseTrace : X2kPt Kbar n k → ZMod p := fun x =>
    if hx : x ∈ S_N then
      fqTrace p d (per x) (X2kSum
        ((frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)).choose)
    else 0
  have hbaseTrace_eq : ∀ (x : X2kPt Kbar n k) (hx : x ∈ S_N) (y : X2k p d n k (per x)),
      incl (per x) y = x → baseTrace x = fqTrace p d (per x) (X2kSum y) := by
    intro x hx y hy
    simp only [baseTrace, hx, ↓reduceDIte]
    have hsp := ((frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)).choose_spec
    rw [hincl_inj (per x) (hsp.trans hy.symm)]
  have htr_cast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (y : X2k p d n k m₁),
      incl m₂ (hm ▸ y) = incl m₁ y ∧
      fqTrace p d m₂ (X2kSum (hm ▸ y)) = fqTrace p d m₁ (X2kSum y) := by
    rintro m₁ _ rfl y; exact ⟨rfl, rfl⟩
  have hbaseTrace_frob : ∀ x ∈ S_N, baseTrace (σ x) = baseTrace x := by
    intro x hx
    obtain ⟨y, hy⟩ := (frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)
    obtain ⟨y', hy'⟩ :=
      (frobX2k_fix_iff (hper_pos (σ x)) (σ x)).mp (hper_fix (σ x) (hSN_frob x hx))
    rw [hbaseTrace_eq x hx y hy, hbaseTrace_eq (σ x) (hSN_frob x hx) y' hy']
    have hp_eq : per (σ x) = per x := hper_frob x
    let y₁ : X2k p d n k (per x) := hp_eq ▸ y'
    have ⟨hy₁_incl, htr_eq⟩ := htr_cast hp_eq y'
    have hy₁ : incl (per x) y₁ = σ x := hy₁_incl.trans hy'
    have hsum_frob : ((X2kSum y₁ : FqSubfield p d (per x)) : Kbar) =
        ((X2kSum y : FqSubfield p d (per x)) : Kbar) ^ (p ^ max 1 d) := by
      change (FqSubfield p d (per x)).subtype (X2kSum y₁) =
        frobRingHom p d ((FqSubfield p d (per x)).subtype (X2kSum y))
      rw [← X2kSum_map, ← X2kSum_map]
      change X2kSum (incl (per x) y₁) = frobRingHom p d (X2kSum (incl (per x) y))
      rw [hy₁]; dsimp only [incl]; rw [hy, ← X2kSum_map]
    rw [← htr_eq]
    exact fqTrace_frob_eq (X2kSum y) (X2kSum y₁) hsum_frob
  have hbaseTrace_scale : ∀ (c : (ZMod p)ˣ) {x}, x ∈ S_N →
      baseTrace (x.scale (zbar c)) = (c : ZMod p) * baseTrace x := by
    intro c x hx
    obtain ⟨y, hy⟩ := (frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)
    have hcx := hSN_scale c hx
    have hp_eq : per x = per (x.scale (zbar c)) := (hper_scale c x).symm
    let y_sc : X2k p d n k (per x) := y.scale (zmodUnitInFq p d (per x) c)
    let yc : X2k p d n k (per (x.scale (zbar c))) := hp_eq ▸ y_sc
    have ⟨hyc_incl, htr_eq⟩ := htr_cast hp_eq y_sc
    have hyc : incl (per (x.scale (zbar c))) yc = x.scale (zbar c) := by
      rw [hyc_incl]
      simp only [incl, y_sc, X2kPt.map_scale]
      have hu : Units.map (FqSubfield p d (per x)).subtype.toMonoidHom
          (zmodUnitInFq p d (per x) c) = zbar c := Units.ext (zmodUnitInFq_coe p d (per x) c)
      rw [hu, hy]
    rw [hbaseTrace_eq x hx y hy, hbaseTrace_eq _ hcx yc hyc, htr_eq, X2kSum_scale]
    have hcu : (zmodUnitInFq p d (per x) c : FqSubfield p d (per x)) =
        zmodInFq p d (per x) (c : ZMod p) := Subtype.ext (zmodUnitInFq_coe p d (per x) c)
    rw [hcu]
    exact fqTrace_mul_zmod p d (per x) (c : ZMod p) (X2kSum y)
  have htrace_at_m : ∀ {m : ℕ} (hm : 1 ≤ m) (y : X2k p d n k m) (hx : incl m y ∈ S_N),
      fqTrace p d m (X2kSum y) =
        ((m / per (incl m y) : ℕ) : ZMod p) * baseTrace (incl m y) := by
    intro m hm y hx
    let x := incl m y
    have hdvd : per x ∣ m :=
      (hper_dvd x hx m hm).mp ((frobX2k_fix_iff hm x).mpr ⟨y, rfl⟩)
    obtain ⟨y₀, hy₀⟩ := (frobX2k_fix_iff (hper_pos x) x).mp (hper_fix x hx)
    rw [hbaseTrace_eq x hx y₀ hy₀]
    have hxy : ((X2kSum y₀ : FqSubfield p d (per x)) : Kbar) =
        ((X2kSum y : FqSubfield p d m) : Kbar) := by
      change (FqSubfield p d (per x)).subtype (X2kSum y₀) = (FqSubfield p d m).subtype (X2kSum y)
      rw [← X2kSum_map, ← X2kSum_map]; exact congr_arg X2kSum hy₀
    exact fqTrace_tower (hper_pos x) hm hdvd (X2kSum y₀) (X2kSum y) hxy

  let S₀ : Finset (X2kPt Kbar n k) := S_N.filter fun x => baseTrace x = 0
  let S₁ : Finset (X2kPt Kbar n k) := S_N.filter fun x => baseTrace x = 1
  let orbs₀ := S₀.image orb
  let orbs₁ := S₁.image orb
  have horb_sum : ∀ (A : Finset (X2kPt Kbar n k)) (hA_sub : A ⊆ S_N)
      (hA_inv : ∀ x ∈ A, σ x ∈ A) (f : ℕ → ℤ),
      (∑ 𝒪 ∈ A.image orb, (𝒪.card : ℤ) * f 𝒪.card) = ∑ x ∈ A, f (per x) := by
    intro A hA_sub hA_inv f
    have hdisj : Set.PairwiseDisjoint (A.image orb : Set (Finset (X2kPt Kbar n k))) id := by
      intro 𝒪₁ h₁ 𝒪₂ h₂ hne
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
      rw [Function.onFun, id, id, Finset.disjoint_left]
      intro z hz₁ hz₂
      exact hne ((horb_mem_eq x₁ (hA_sub hx₁) z hz₁).1.symm.trans
        (horb_mem_eq x₂ (hA_sub hx₂) z hz₂).1)
    have hbiU : (A.image orb).biUnion id = A := by
      ext y; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      refine ⟨?_, fun hy => ⟨orb y, ⟨y, hy, rfl⟩, horb_self y⟩⟩
      rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      clear hy hj
      induction j with
      | zero => exact hx
      | succ t ih => rw [Function.iterate_succ_apply']; exact hA_inv _ ih
    conv_rhs => rw [← hbiU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun 𝒪 h𝒪 => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h𝒪
    have hconst : (∑ y ∈ orb x, f (per y)) = ∑ _y ∈ orb x, f (orb x).card :=
      Finset.sum_congr rfl fun y hy => by
        rw [(horb_mem_eq x (hA_sub hx) y hy).2.2, horb_card x (hA_sub hx)]
    rw [id, hconst, Finset.sum_const, nsmul_eq_mul]
  have hS_inv : ∀ (t : ZMod p) (x : X2kPt Kbar n k),
      x ∈ S_N.filter (fun z => baseTrace z = t) →
      σ x ∈ S_N.filter (fun z => baseTrace z = t) := fun t x hx => by
    have ⟨hxN, htx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hSN_frob x hxN, (hbaseTrace_frob x hxN).trans htx⟩

  let G₀ : PowerSeries ℤ := ∏ 𝒪 ∈ orbs₀, invOneSubXPow 𝒪.card
  let G₁ : PowerSeries ℤ := ∏ 𝒪 ∈ orbs₁, (oneSubXPow 𝒪.card * invOneSubXPow (p * 𝒪.card))
  let L₀ : PowerSeries ℤ :=
    ∑ 𝒪 ∈ orbs₀, PowerSeries.mk fun j => if j ≠ 0 ∧ 𝒪.card ∣ j then (𝒪.card : ℤ) else 0
  let L₁ : PowerSeries ℤ :=
    ∑ 𝒪 ∈ orbs₁,
      ((PowerSeries.mk fun j => if j ≠ 0 ∧ 𝒪.card ∣ j then -(𝒪.card : ℤ) else 0) +
       (PowerSeries.mk fun j => if j ≠ 0 ∧ p * 𝒪.card ∣ j then ((p * 𝒪.card : ℕ) : ℤ) else 0))
  have horb_pos : ∀ 𝒪 ∈ orbs₀ ∪ orbs₁, 1 ≤ 𝒪.card := fun 𝒪 h𝒪 => by
    rcases Finset.mem_union.mp h𝒪 with h | h <;>
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      rw [horb_card x (Finset.mem_filter.mp hx).1]; exact hper_pos x
  have hG₀_deriv : PowerSeries.X * PowerSeries.derivative G₀ = L₀ * G₀ :=
    X_mul_derivative_prod_eq orbs₀ _ _ fun 𝒪 h𝒪 =>
      X_mul_derivative_invOneSubXPow (horb_pos 𝒪 (Finset.mem_union_left _ h𝒪))
  have hG₁_deriv : PowerSeries.X * PowerSeries.derivative G₁ = L₁ * G₁ :=
    X_mul_derivative_prod_eq orbs₁ _ _ fun 𝒪 h𝒪 =>
      X_mul_derivative_mul_eq
        (X_mul_derivative_oneSubXPow (horb_pos 𝒪 (Finset.mem_union_right _ h𝒪)))
        (X_mul_derivative_invOneSubXPow
          (Nat.mul_pos (Fact.out : p.Prime).pos (horb_pos 𝒪 (Finset.mem_union_right _ h𝒪))))
  refine ⟨G₀ * G₁, ?_, ?_⟩
  · have hc0 : PowerSeries.constantCoeff G₀ = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun 𝒪 _ => constantCoeff_invOneSubXPow 𝒪.card
    have hc1 : PowerSeries.constantCoeff G₁ = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun 𝒪 h𝒪 => by
        rw [map_mul, constantCoeff_oneSubXPow (horb_pos 𝒪 (Finset.mem_union_right _ h𝒪)),
          constantCoeff_invOneSubXPow, mul_one]
    rw [map_mul, hc0, hc1, mul_one]
  · intro m hm
    rw [X_mul_derivative_mul_eq hG₀_deriv hG₁_deriv, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    have hq1_le : q.1 ≤ N := by
      have := Finset.mem_antidiagonal.mp hq; have := (Finset.mem_Icc.mp hm).2; omega
    cases hq1 : q.1 with
    | zero => simp [L₀, L₁]
    | succ r =>
      let j := r + 1
      have hj_pos : 1 ≤ j := Nat.succ_pos r
      have hj0 : j ≠ 0 := Nat.succ_ne_zero r
      have hj_mem : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩
      simp only [PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      have hL₀_c : PowerSeries.coeff j L₀ = ∑ x ∈ S₀, if per x ∣ j then (1 : ℤ) else 0 := by
        simp only [L₀, map_sum, PowerSeries.coeff_mk, hj0, ne_eq, not_false_eq_true, true_and]
        rw [← horb_sum S₀ (Finset.filter_subset _ _) (hS_inv 0)
          (fun d => if d ∣ j then (1 : ℤ) else 0)]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      have hL₁_c : PowerSeries.coeff j L₁ =
          ∑ x ∈ S₁, ((if p * per x ∣ j then (p : ℤ) else 0) -
            (if per x ∣ j then (1 : ℤ) else 0)) := by
        simp only [L₁, map_sum, map_add, PowerSeries.coeff_mk, hj0, ne_eq, not_false_eq_true,
          true_and]
        rw [← horb_sum S₁ (Finset.filter_subset _ _) (hS_inv 1)
          (fun d => (if p * d ∣ j then (p : ℤ) else 0) - (if d ∣ j then (1 : ℤ) else 0))]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> push_cast <;> ring

      apply Int.cast_injective (α := ℂ)
      let ω := expTwoPiI p
      have hω : ω ^ p = 1 := expTwoPiI_pow (Fact.out : p.Prime).ne_zero
      have hω1 : ω ≠ 1 := expTwoPiI_ne_one (Fact.out : p.Prime).one_lt
      rw [← sum_X2k_canonicalAddChar_eq_moment hω hω1 hj_pos]
      let Wj : Finset (X2kPt Kbar n k) := Finset.univ.image (incl j)
      have hWj_sub : Wj ⊆ S_N := fun x hx => Finset.mem_biUnion.mpr ⟨j, hj_mem, hx⟩
      have hWj_iff : ∀ x ∈ S_N, x ∈ Wj ↔ per x ∣ j := fun x hx => by
        simp only [Wj, Finset.mem_image, Finset.mem_univ, true_and]
        rw [← frobX2k_fix_iff hj_pos, hper_dvd x hx j hj_pos]
      have hsum_Wj : (∑ y : X2k p d n k j, canonicalAddChar p d j ω hω (X2kSum y)) =
          ∑ x ∈ Wj, ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val := by
        refine Finset.sum_bij (fun y _ => incl j y)
          (fun y _ => Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h => hincl_inj j h)
          (fun x hx => by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨y, Finset.mem_univ _, rfl⟩)
          (fun y _ => by
            simp only [canonicalAddChar_apply]
            rw [htrace_at_m hj_pos y
              (hWj_sub (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩))])
      rw [hsum_Wj, ← Finset.sum_filter_add_sum_filter_not Wj (fun x => baseTrace x = 0)]
      have hpart0 : (∑ x ∈ Wj.filter (fun x => baseTrace x = 0),
          ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val) =
          ((∑ x ∈ S₀, if per x ∣ j then (1 : ℤ) else 0 : ℤ) : ℂ) := by
        have hfeq : Wj.filter (fun x => baseTrace x = 0) = S₀.filter (fun x => per x ∣ j) := by
          ext x; simp only [S₀, Finset.mem_filter]
          exact ⟨fun ⟨hxW, h0⟩ => ⟨⟨hWj_sub hxW, h0⟩, (hWj_iff x (hWj_sub hxW)).mp hxW⟩,
            fun ⟨⟨hxN, h0⟩, hdvd⟩ => ⟨(hWj_iff x hxN).mpr hdvd, h0⟩⟩
        have hconst : (∑ x ∈ S₀.filter (fun x => per x ∣ j),
            ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val) =
            ∑ _x ∈ S₀.filter (fun x => per x ∣ j), (1 : ℂ) :=
          Finset.sum_congr rfl fun x hx => by
            have h0 : baseTrace x = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            simp [h0]
        rw [hfeq, hconst]
        simp
      have hpart1 : (∑ x ∈ Wj.filter (fun x => ¬ baseTrace x = 0),
          ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val) =
          ((∑ x ∈ S₁, ((if p * per x ∣ j then (p : ℤ) else 0) -
            (if per x ∣ j then (1 : ℤ) else 0)) : ℤ) : ℂ) := by
        let T1 := S₁.filter (fun x => per x ∣ j)
        have hbij : (∑ x ∈ Wj.filter (fun x => ¬ baseTrace x = 0),
            ω ^ (((j / per x : ℕ) : ZMod p) * baseTrace x).val) =
            ∑ pcy ∈ (Finset.univ : Finset (ZMod p)ˣ) ×ˢ T1,
              ω ^ (((j / per pcy.2 : ℕ) : ZMod p) * (pcy.1 : ZMod p)).val := by
          refine Finset.sum_bij
            (fun x hx =>
              let cu : (ZMod p)ˣ := Units.mk0 (baseTrace x) (Finset.mem_filter.mp hx).2
              (cu, x.scale (zbar cu⁻¹)))
            (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun pcy hpcy => ?_) (fun x hx => ?_)
          · obtain ⟨hxW, hbt0⟩ := Finset.mem_filter.mp hx
            have hxN := hWj_sub hxW
            refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hSN_scale _ hxN, ?_⟩, ?_⟩⟩
            · rw [hbaseTrace_scale _ hxN]; exact inv_mul_cancel₀ hbt0
            · rw [hper_scale]; exact (hWj_iff x hxN).mp hxW
          · have hbt_eq : baseTrace x₁ = baseTrace x₂ :=
              congr_arg (fun t : (ZMod p)ˣ × _ => (t.1 : ZMod p)) h
            have hcu_eq : Units.mk0 (baseTrace x₁) (Finset.mem_filter.mp hx₁).2 =
                Units.mk0 (baseTrace x₂) (Finset.mem_filter.mp hx₂).2 := Units.ext hbt_eq
            have hsc : x₁.scale (zbar (Units.mk0 (baseTrace x₁) (Finset.mem_filter.mp hx₁).2)⁻¹) =
                x₂.scale (zbar (Units.mk0 (baseTrace x₁) (Finset.mem_filter.mp hx₁).2)⁻¹) := by
              have h2 := congr_arg Prod.snd h; rwa [← hcu_eq] at h2
            have h3 := congr_arg (X2kPt.scale (zbar (Units.mk0 (baseTrace x₁)
              (Finset.mem_filter.mp hx₁).2))) hsc
            simpa [X2kPt.scale_mul, hzbar_mul, hzbar_one, X2kPt.scale_one] using h3
          · obtain ⟨_, hy⟩ := Finset.mem_product.mp hpcy
            obtain ⟨hyS1, hdvd⟩ := Finset.mem_filter.mp hy
            obtain ⟨hyN, hbt1⟩ := Finset.mem_filter.mp hyS1
            have hbt : baseTrace (pcy.2.scale (zbar pcy.1)) = (pcy.1 : ZMod p) := by
              rw [hbaseTrace_scale _ hyN, hbt1, mul_one]
            have hmem : pcy.2.scale (zbar pcy.1) ∈ Wj.filter (fun x => ¬ baseTrace x = 0) :=
              Finset.mem_filter.mpr ⟨(hWj_iff _ (hSN_scale pcy.1 hyN)).mpr (by rwa [hper_scale]),
                by rw [hbt]; exact pcy.1.ne_zero⟩
            refine ⟨pcy.2.scale (zbar pcy.1), hmem, ?_⟩
            have hcu : Units.mk0 (baseTrace (pcy.2.scale (zbar pcy.1)))
                (Finset.mem_filter.mp hmem).2 = pcy.1 := Units.ext hbt
            refine Prod.ext hcu ?_
            simp [hcu, X2kPt.scale_mul, hzbar_mul, hzbar_one, X2kPt.scale_one]
          · simp only [hper_scale, Units.val_mk0]
        rw [hbij, Finset.sum_product_right]
        have hinner : ∀ y ∈ T1,
            (∑ c : (ZMod p)ˣ, ω ^ (((j / per y : ℕ) : ZMod p) * (c : ZMod p)).val) =
            (((if p * per y ∣ j then (p : ℤ) else 0) - 1 : ℤ) : ℂ) := by
          intro y hy
          have hdvd : per y ∣ j := (Finset.mem_filter.mp hy).2
          by_cases hpdvd : p * per y ∣ j
          · have hq0 : ((j / per y : ℕ) : ZMod p) = 0 := by
              obtain ⟨t, ht⟩ := hpdvd
              have h1 : per y * (j / per y) = per y * (p * t) := by
                rw [Nat.mul_div_cancel' hdvd, ht]; ring
              exact (ZMod.natCast_eq_zero_iff _ _).mpr
                ⟨t, Nat.eq_of_mul_eq_mul_left (hper_pos y) h1⟩
            simp only [hq0, zero_mul, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
              ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, nsmul_eq_mul, mul_one,
              hpdvd, ↓reduceIte, Int.cast_sub, Int.cast_natCast, Int.cast_one]
            rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
          · have hq0 : ((j / per y : ℕ) : ZMod p) ≠ 0 := by
              intro h0
              obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
              apply hpdvd
              refine ⟨t, ?_⟩
              have h1 := Nat.mul_div_cancel' hdvd
              rw [ht] at h1; linarith
            let qu : (ZMod p)ˣ := Units.mk0 ((j / per y : ℕ) : ZMod p) hq0
            have hperm : (∑ c : (ZMod p)ˣ, ω ^ (((j / per y : ℕ) : ZMod p) * (c : ZMod p)).val) =
                ∑ t ∈ Finset.univ.erase (0 : ZMod p), ω ^ t.val := by
              refine Finset.sum_bij (fun c _ => (qu * c : (ZMod p)ˣ).1)
                (fun c _ => Finset.mem_erase.mpr ⟨(qu * c).ne_zero, Finset.mem_univ _⟩)
                (fun c₁ _ c₂ _ h => mul_left_cancel (Units.ext h))
                (fun t ht => ⟨qu⁻¹ * Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _,
                  by simp⟩)
                (fun c _ => rfl)
            rw [hperm, sum_zmod_units_pow_eq_neg_one hω hω1]
            simp [hpdvd]
        rw [Finset.sum_congr rfl hinner, ← Int.cast_sum]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not S₁ (fun y => per y ∣ j)]
        have hzero : (∑ y ∈ S₁.filter (fun y => ¬ per y ∣ j),
            ((if p * per y ∣ j then (p : ℤ) else 0) - (if per y ∣ j then (1 : ℤ) else 0))) = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have hndvd : ¬ per y ∣ j := (Finset.mem_filter.mp hy).2
            have hnp : ¬ p * per y ∣ j := fun h => hndvd (dvd_of_mul_left_dvd h)
            simp [hndvd, hnp]
        rw [hzero, add_zero]
        exact Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
      rw [hpart0, hpart1, map_add, hL₀_c, hL₁_c, Int.cast_add]

end EulerApprox

section MomentZetaSeries

def expSeriesCoeff (M : ℕ → ℤ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    ((n + 1 : ℕ) : ℚ)⁻¹ *
      ∑ j : Fin (n + 1), (M (j.1 + 1) : ℚ) * expSeriesCoeff M (n - j.1)
termination_by n => n

@[simp]
lemma expSeriesCoeff_zero (M : ℕ → ℤ) : expSeriesCoeff M 0 = 1 := by
  simp [expSeriesCoeff]

lemma expSeriesCoeff_succ (M : ℕ → ℤ) (n : ℕ) :
    expSeriesCoeff M (n + 1) =
      ((n + 1 : ℕ) : ℚ)⁻¹ *
        ∑ j : Fin (n + 1), (M (j.1 + 1) : ℚ) * expSeriesCoeff M (n - j.1) := by
  rw [expSeriesCoeff]

def momentZetaSeries (p d n k : ℕ) [Fact p.Prime] : PowerSeries ℚ :=
  PowerSeries.mk (expSeriesCoeff (fun m => hyperKloostermanMoment p d n k m))

@[simp]
lemma constantCoeff_momentZetaSeries (p d n k : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (momentZetaSeries p d n k) = 1 := by
  simp [momentZetaSeries]

theorem X_mul_derivative_momentZetaSeries (p d n k : ℕ) [Fact p.Prime] :
    PowerSeries.X * PowerSeries.derivative (momentZetaSeries p d n k) =
      PowerSeries.mk (fun m => if m = 0 then 0 else (hyperKloostermanMoment p d n k m : ℚ)) *
        momentZetaSeries p d n k := by
  ext m
  cases m with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero,
      momentZetaSeries]
    rw [expSeriesCoeff_succ, mul_comm, ← Nat.cast_succ,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
      Fin.sum_univ_eq_sum_range
        (fun j => (hyperKloostermanMoment p d n k (j + 1) : ℚ) *
          expSeriesCoeff (fun m => hyperKloostermanMoment p d n k m) (r - j)) (r + 1)]
    exact Finset.sum_congr rfl fun j _ => by congr 2; omega

theorem exists_int_coeff_momentZetaSeries (p d n k : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∃ z : ℤ, PowerSeries.coeff m (momentZetaSeries p d n k) = (z : ℚ) :=
  coeff_exp_int_of_euler_factors (fun m => hyperKloostermanMoment p d n k m)
    (momentZetaSeries p d n k) (constantCoeff_momentZetaSeries p d n k)
    (X_mul_derivative_momentZetaSeries p d n k) (exists_euler_approx_moment p d n k)

def momentZetaCoeff (p d n k : ℕ) [Fact p.Prime] (m : ℕ) : ℤ :=
  (exists_int_coeff_momentZetaSeries p d n k m).choose

@[simp]
theorem coeff_momentZetaSeries_eq_intCast (p d n k m : ℕ) [Fact p.Prime] :
    PowerSeries.coeff m (momentZetaSeries p d n k) = (momentZetaCoeff p d n k m : ℚ) :=
  (exists_int_coeff_momentZetaSeries p d n k m).choose_spec

@[simp]
theorem momentZetaCoeff_zero (p d n k : ℕ) [Fact p.Prime] :
    momentZetaCoeff p d n k 0 = 1 := by
  have h := coeff_momentZetaSeries_eq_intCast p d n k 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_momentZetaSeries] at h
  exact_mod_cast h.symm

theorem abs_momentZetaCoeff_le (p d n k : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, |(momentZetaCoeff p d n k m : ℝ)| ≤ C ^ m := by
  let d' := max 1 d
  let C : ℝ := ((p ^ d' : ℝ)) ^ (1 + 2 * k * n)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hC : 1 ≤ C := one_le_pow₀ (one_le_pow₀ hp1)
  have hM_le : ∀ j : ℕ, (hyperKloostermanMoment p d n k j : ℝ) ≤ C ^ j := by
    intro j
    by_cases hd : 1 ≤ d
    · have h1 := hyperKloostermanMoment_le (p := p) (d := d) (n := n) (k := k) (m := j) hd
      simpa [C, d', max_eq_right hd] using (Int.cast_le (R := ℝ)).mpr h1
    · have hd0 : d = 0 := by omega
      subst hd0
      have heq_m : hyperKloostermanMoment p 0 n k j = hyperKloostermanMoment p 1 n k j := rfl
      rw [heq_m]
      have h1 := hyperKloostermanMoment_le (p := p) (d := 1) (n := n) (k := k) (m := j) le_rfl
      simpa [C, d'] using (Int.cast_le (R := ℝ)).mpr h1
  have hnonneg : ∀ m : ℕ, (0 : ℝ) ≤ (momentZetaCoeff p d n k m : ℝ) := fun m => by
    have hq := coeff_nonneg_of_X_mul_derivative (fun m => hyperKloostermanMoment p d n k m)
      (momentZetaSeries p d n k) (constantCoeff_momentZetaSeries p d n k)
      (X_mul_derivative_momentZetaSeries p d n k)
      (fun j _ => hyperKloostermanMoment_nonneg p d n k j) m
    rw [coeff_momentZetaSeries_eq_intCast] at hq
    exact_mod_cast hq
  have hbound : ∀ m : ℕ, (momentZetaCoeff p d n k m : ℝ) ≤ C ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ r =>
        have hrec_q : ((momentZetaCoeff p d n k (r + 1) : ℤ) : ℚ) =
            ((r + 1 : ℕ) : ℚ)⁻¹ *
              ∑ j : Fin (r + 1),
                (hyperKloostermanMoment p d n k (j.1 + 1) : ℚ) *
                  ((momentZetaCoeff p d n k (r - j.1) : ℤ) : ℚ) := by
          have h1 := coeff_momentZetaSeries_eq_intCast p d n k (r + 1)
          rw [momentZetaSeries, PowerSeries.coeff_mk, expSeriesCoeff_succ] at h1
          rw [← h1]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 := coeff_momentZetaSeries_eq_intCast p d n k (r - j.1)
          rw [momentZetaSeries, PowerSeries.coeff_mk] at h2
          rw [h2]
        have hrec : (momentZetaCoeff p d n k (r + 1) : ℝ) =
            ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (hyperKloostermanMoment p d n k (j.1 + 1) : ℝ) *
                  (momentZetaCoeff p d n k (r - j.1) : ℝ) := by
          simpa using congr_arg (Rat.cast (K := ℝ)) hrec_q
        rw [hrec]
        have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
        calc
          ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (hyperKloostermanMoment p d n k (j.1 + 1) : ℝ) *
                  (momentZetaCoeff p d n k (r - j.1) : ℝ)
            ≤ ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (r + 1), C ^ (r + 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
                (inv_nonneg.mpr hr_pos.le)
              calc
                (hyperKloostermanMoment p d n k (j.1 + 1) : ℝ) *
                    (momentZetaCoeff p d n k (r - j.1) : ℝ)
                  ≤ C ^ (j.1 + 1) * C ^ (r - j.1) :=
                    mul_le_mul (hM_le (j.1 + 1)) (ih (r - j.1) (by omega)) (hnonneg _)
                      (pow_nonneg (le_trans zero_le_one hC) _)
                _ = C ^ (r + 1) := by rw [← pow_add]; congr 1; omega
          _ = C ^ (r + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hr_pos.ne']
  exact ⟨C, hC, fun m => by rw [abs_of_nonneg (hnonneg m)]; exact hbound m⟩

theorem moment_div_le_momentZetaCoeff {p d n k m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (hyperKloostermanMoment p d n k m : ℝ) / (m : ℝ) ≤ (momentZetaCoeff p d n k m : ℝ) := by
  have hq := div_le_coeff_of_X_mul_derivative (fun m => hyperKloostermanMoment p d n k m)
    (momentZetaSeries p d n k) (constantCoeff_momentZetaSeries p d n k)
    (X_mul_derivative_momentZetaSeries p d n k)
    (fun j _ => hyperKloostermanMoment_nonneg p d n k j) m hm
  rw [coeff_momentZetaSeries_eq_intCast] at hq
  exact_mod_cast hq

end MomentZetaSeries

end GammaDwork

end

end
