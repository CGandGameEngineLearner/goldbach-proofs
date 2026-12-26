import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncD1
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_GWXOnePointRealJ
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.GeometricFrobenius
import Mathlib.LinearAlgebra.Matrix.Trace

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncJ
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Polynomial MvPolynomial
open GouGWXOnePointD1Stalk GouGWXOnePointD1FactorAndDescent AstraIncD1
open GouGWXOnePointSheafComplex


namespace AstraIncJ


noncomputable section


universe u



abbrev DiagIdx (j : ℕ) : Type := { p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2 }




def collapseFin {j : ℕ} (e : DiagIdx j) (m : Fin (j + 1)) : Fin j :=
  if hme : m = e.1.2 then ⟨e.1.1.1, lt_of_lt_of_le e.2 (Nat.le_of_lt_succ e.1.2.2)⟩
  else if h : m.1 < e.1.2.1 then ⟨m.1, lt_of_lt_of_le h (Nat.le_of_lt_succ e.1.2.2)⟩
  else ⟨m.1 - 1, by
    have hm := m.2
    have hne : m.1 ≠ e.1.2.1 := fun heq ↦ hme (Fin.ext heq)
    omega⟩


lemma collapseFin_eq_at_pair {j : ℕ} (e : DiagIdx j) :
    collapseFin e e.1.1 = collapseFin e e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  have hlt : e.1.1.1 < e.1.2.1 := e.2
  simp [collapseFin, hne, hlt]


lemma collapseFin_comp_succAbove {j : ℕ} (e : DiagIdx j) :
    collapseFin e ∘ e.1.2.succAbove = id := by
  funext m
  ext
  simp only [Function.comp_apply, id_eq, collapseFin]
  have hne : e.1.2.succAbove m ≠ e.1.2 := Fin.succAbove_ne e.1.2 m
  simp only [hne, ↓reduceDIte]
  by_cases hlt : m.castSucc < e.1.2
  · have hs : e.1.2.succAbove m = m.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt
    simp only [hs, Fin.val_castSucc]
    split_ifs <;> [rfl; (exfalso; exact ‹¬ (m.1 < e.1.2.1)› hlt)]
  · have hs : e.1.2.succAbove m = m.succ := Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)
    have hle : e.1.2.1 ≤ m.1 := le_of_not_gt hlt
    simp only [hs, Fin.val_succ]
    split_ifs <;> [omega; simp]


section GeneralJ


variable {k : Type u} [Field k]
variable (L : ℕ × ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)






abbrev R_Pj (j : ℕ) : Type u :=
  AmbPoly0 k L j ⧸ incidencePolyIdeal0 (k := k) L a b D hs j



def xPj (j : ℕ) (ν : Fin j) : R_Pj (k := k) L a b D hs j :=
  Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr ν))



def σPjRingHom (j : ℕ) (g : Equiv.Perm (Fin j)) :
    R_Pj (k := k) L a b D hs j →+* R_Pj (k := k) L a b D hs j :=
  reindexQuotRingHom L a b D hs g


lemma σPjRingHom_xPj (j : ℕ) (g : Equiv.Perm (Fin j)) (ν : Fin j) :
    σPjRingHom L a b D hs j g (xPj L a b D hs j ν) = xPj L a b D hs j (g ν) := by
  simp [σPjRingHom, xPj, reindexQuotRingHom, reindexAmbPoly0]


lemma σPjRingHom_comp (j : ℕ) (g₁ g₂ : Equiv.Perm (Fin j)) :
    (σPjRingHom L a b D hs j g₁).comp (σPjRingHom L a b D hs j g₂) =
      σPjRingHom L a b D hs j (g₁ * g₂) := by
  rw [σPjRingHom, σPjRingHom, σPjRingHom, reindexQuotRingHom_comp]
  rfl


lemma σPjRingHom_one (j : ℕ) :
    σPjRingHom L a b D hs j (1 : Equiv.Perm (Fin j)) = RingHom.id _ := by
  rw [σPjRingHom]
  exact reindexQuotRingHom_id L a b D hs


lemma σPjRingHom_base (j : ℕ) (g : Equiv.Perm (Fin j)) (f : CoordX0 k L) :
    σPjRingHom L a b D hs j g (baseToQuot L a b D hs j f) = baseToQuot L a b D hs j f :=
  RingHom.congr_fun (reindexQuotRingHom_comp_base L a b D hs g) f



def R_PbarjSubring (j : ℕ) : Subring (R_Pj (k := k) L a b D hs j) :=
  { carrier := {r | ∀ g : Equiv.Perm (Fin j), σPjRingHom L a b D hs j g r = r}
    , mul_mem' {r₁ r₂} h₁ h₂ g := by rw [map_mul, h₁ g, h₂ g]
    , one_mem' _ := map_one _
    , add_mem' {r₁ r₂} h₁ h₂ g := by rw [map_add, h₁ g, h₂ g]
    , zero_mem' _ := map_zero _
    , neg_mem' {r} h g := by rw [map_neg, h g] }


abbrev R_Pbarj (j : ℕ) : Type u := R_PbarjSubring (k := k) L a b D hs j



def ϖBarjRingHom (j : ℕ) : R_Pbarj (k := k) L a b D hs j →+* R_Pj (k := k) L a b D hs j :=
  (R_PbarjSubring L a b D hs j).subtype


def qBarjRingHom (j : ℕ) : CoordX0 k L →+* R_Pbarj (k := k) L a b D hs j :=
  (baseToQuot L a b D hs j).codRestrict (R_PbarjSubring L a b D hs j) fun f g ↦
    σPjRingHom_base L a b D hs j g f






def dPj (j : ℕ) : R_Pj (k := k) L a b D hs j :=
  ∏ p ∈ (Finset.univ : Finset (Fin j)).offDiag, (xPj L a b D hs j p.1 - xPj L a b D hs j p.2)


lemma σPjRingHom_dPj (j : ℕ) (g : Equiv.Perm (Fin j)) :
    σPjRingHom L a b D hs j g (dPj L a b D hs j) = dPj L a b D hs j := by
  rw [dPj, map_prod]
  refine Finset.prod_equiv (Equiv.prodCongr g g) ?_ ?_
  · intro p
    simp [Finset.mem_offDiag]
  · intro p _
    rw [map_sub, σPjRingHom_xPj, σPjRingHom_xPj]
    rfl



def dPbarj (j : ℕ) : R_Pbarj (k := k) L a b D hs j :=
  ⟨dPj L a b D hs j, fun g ↦ σPjRingHom_dPj L a b D hs j g⟩




abbrev R_Uj (j : ℕ) : Type u := Localization.Away (dPj (k := k) L a b D hs j)
abbrev R_Ij (j : ℕ) : Type u := Localization.Away (dPbarj (k := k) L a b D hs j)



def ϖjRingHom (j : ℕ) : R_Ij (k := k) L a b D hs j →+* R_Uj (k := k) L a b D hs j :=
  IsLocalization.Away.lift (dPbarj L a b D hs j)
    (g := (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)).comp (ϖBarjRingHom L a b D hs j))
    (by
      change IsUnit (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j))
      exact IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j))


lemma ϖjRingHom_algebraMap (j : ℕ) (r : R_Pbarj L a b D hs j) :
    ϖjRingHom L a b D hs j (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) r) =
      algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (ϖBarjRingHom L a b D hs j r) :=
  IsLocalization.Away.lift_eq (dPbarj L a b D hs j) _ r







def σUjRingHom (j : ℕ) (g : Equiv.Perm (Fin j)) :
    R_Uj (k := k) L a b D hs j →+* R_Uj (k := k) L a b D hs j :=
  IsLocalization.Away.lift (dPj L a b D hs j)
    (g := (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)).comp (σPjRingHom L a b D hs j g))
    (by
      change IsUnit (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
        (σPjRingHom L a b D hs j g (dPj L a b D hs j)))
      rw [σPjRingHom_dPj]
      exact IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j))


lemma σUjRingHom_algebraMap (j : ℕ) (g : Equiv.Perm (Fin j)) (r : R_Pj L a b D hs j) :
    σUjRingHom L a b D hs j g (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r) =
      algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (σPjRingHom L a b D hs j g r) :=
  IsLocalization.Away.lift_eq (dPj L a b D hs j) _ r


lemma σUjRingHom_comp (j : ℕ) (g₁ g₂ : Equiv.Perm (Fin j)) :
    (σUjRingHom L a b D hs j g₁).comp (σUjRingHom L a b D hs j g₂) =
      σUjRingHom L a b D hs j (g₁ * g₂) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPj L a b D hs j))
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply, σUjRingHom, IsLocalization.Away.lift_eq]
  rw [← RingHom.comp_apply (σPjRingHom L a b D hs j g₁), σPjRingHom_comp]


lemma σUjRingHom_one (j : ℕ) :
    σUjRingHom L a b D hs j (1 : Equiv.Perm (Fin j)) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPj L a b D hs j))
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply, RingHom.id_apply, σUjRingHom, IsLocalization.Away.lift_eq,
    σPjRingHom_one]


lemma σUjRingHom_comp_ϖjRingHom (j : ℕ) (g : Equiv.Perm (Fin j)) :
    (σUjRingHom L a b D hs j g).comp (ϖjRingHom L a b D hs j) = ϖjRingHom L a b D hs j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPbarj L a b D hs j))
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply]
  rw [ϖjRingHom_algebraMap, σUjRingHom_algebraMap]
  congr 1
  exact r.2 g






def symPolyPj (j : ℕ) : (R_Pj (k := k) L a b D hs j)[X] :=
  ∏ μ : Fin j, (Polynomial.X - Polynomial.C (xPj L a b D hs j μ))


lemma symPolyPj_monic (j : ℕ) : (symPolyPj L a b D hs j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _


lemma map_symPolyPj_σPj (j : ℕ) (g : Equiv.Perm (Fin j)) :
    (symPolyPj L a b D hs j).map (σPjRingHom L a b D hs j g) = symPolyPj L a b D hs j := by
  rw [symPolyPj, Polynomial.map_prod]
  refine Finset.prod_equiv g (fun _ ↦ by simp) fun μ _ ↦ ?_
  simp [σPjRingHom_xPj]



def symPolyPbarj (j : ℕ) : (R_Pbarj (k := k) L a b D hs j)[X] :=
  ∑ n ∈ (symPolyPj L a b D hs j).support,
    Polynomial.monomial n
      ⟨(symPolyPj L a b D hs j).coeff n, fun g ↦ by
        have h := congrArg (fun p ↦ p.coeff n) (map_symPolyPj_σPj L a b D hs j g)
        simpa [Polynomial.coeff_map] using h⟩


lemma map_symPolyPbarj (j : ℕ) :
    (symPolyPbarj L a b D hs j).map (ϖBarjRingHom L a b D hs j) = symPolyPj L a b D hs j := by
  rw [symPolyPbarj, Polynomial.map_sum]
  simp only [Polynomial.map_monomial, ϖBarjRingHom, Subring.coe_subtype]
  exact (symPolyPj L a b D hs j).as_sum_support.symm


lemma symPolyPbarj_monic (j : ℕ) : (symPolyPbarj L a b D hs j).Monic := by
  have hmap := map_symPolyPbarj L a b D hs j
  have hm := symPolyPj_monic L a b D hs j
  have hdeg : (symPolyPbarj L a b D hs j).natDegree = (symPolyPj L a b D hs j).natDegree := by
    rw [← hmap, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
  apply Subtype.ext
  change (ϖBarjRingHom L a b D hs j) ((symPolyPbarj L a b D hs j).coeff _) = 1
  rw [← Polynomial.coeff_map, hmap]
  exact hm


lemma isIntegral_xPj_over_Pbarj (j : ℕ) (ν : Fin j) :
    letI : Algebra (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) := (ϖBarjRingHom L a b D hs j).toAlgebra
    IsIntegral (R_Pbarj L a b D hs j) (xPj L a b D hs j ν) := by
  let _ : Algebra (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) := (ϖBarjRingHom L a b D hs j).toAlgebra
  refine ⟨symPolyPbarj L a b D hs j, symPolyPbarj_monic L a b D hs j, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  change Polynomial.eval (xPj L a b D hs j ν)
    ((symPolyPbarj L a b D hs j).map (ϖBarjRingHom L a b D hs j)) = 0
  rw [map_symPolyPbarj, symPolyPj, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)



lemma finite_ϖBarjRingHom (j : ℕ) : (ϖBarjRingHom (k := k) L a b D hs j).Finite := by
  let _ : Algebra (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) := (ϖBarjRingHom L a b D hs j).toAlgebra
  change Module.Finite (R_Pbarj L a b D hs j) (R_Pj L a b D hs j)
  have htop : Algebra.adjoin (R_Pbarj L a b D hs j) (Set.range (xPj L a b D hs j)) = ⊤ := by
    rw [eq_top_iff]
    intro r htop_r
    clear htop_r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) (MvPolynomial.C c) =
          algebraMap (R_Pbarj L a b D hs j) (R_Pj L a b D hs j)
            ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), fun g ↦ by
              simp [σPjRingHom, reindexQuotRingHom, reindexAmbPoly0]⟩ := rfl
      rw [hc]
      exact Subalgebra.algebraMap_mem _ _
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂
    | mul_X p v hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      rcases v with ℓ | ν
      · have hℓ : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) (MvPolynomial.X (Sum.inl ℓ)) =
            algebraMap (R_Pbarj L a b D hs j) (R_Pj L a b D hs j)
              (qBarjRingHom L a b D hs j (MvPolynomial.X ℓ)) := by
          change _ = baseToQuot L a b D hs j (MvPolynomial.X ℓ)
          simp [baseToQuot]
        rw [hℓ]
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin ⟨ν, rfl⟩
  have hfg : (Algebra.adjoin (R_Pbarj L a b D hs j) (Set.range (xPj L a b D hs j))).toSubmodule.FG :=
    fg_adjoin_of_finite (Set.finite_range _) (by
      rintro _ ⟨ν, rfl⟩
      exact isIntegral_xPj_over_Pbarj L a b D hs j ν)
  rw [Module.finite_def]
  rwa [htop] at hfg




lemma finite_ϖjRingHom (j : ℕ) : (ϖjRingHom (k := k) L a b D hs j).Finite := by
  classical
  let _ : Algebra (R_Ij L a b D hs j) (R_Uj L a b D hs j) := (ϖjRingHom L a b D hs j).toAlgebra
  let _ : Algebra (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) := (ϖBarjRingHom L a b D hs j).toAlgebra
  change Module.Finite (R_Ij L a b D hs j) (R_Uj L a b D hs j)
  have hfinP : Module.Finite (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) :=
    finite_ϖBarjRingHom L a b D hs j
  obtain ⟨sP, hsP⟩ := Module.finite_def.mp hfinP
  rw [Module.finite_def]
  refine ⟨sP.image (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)), ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨r, s_pow⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (dPj L a b D hs j)) z
  obtain ⟨n, hn⟩ := s_pow.2
  dsimp only at hz
  rw [← hn] at hz
  have hmem : r ∈ Submodule.span (R_Pbarj L a b D hs j) (sP : Set (R_Pj L a b D hs j)) := by
    rw [hsP]; trivial
  rw [Finsupp.mem_span_iff_linearCombination] at hmem
  obtain ⟨c, hc⟩ := hmem
  let invdn : R_Ij L a b D hs j :=
    IsLocalization.mk' (R_Ij L a b D hs j) 1
      (⟨(dPbarj L a b D hs j) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (dPbarj L a b D hs j))
  have hinvdn_map : ϖjRingHom L a b D hs j invdn *
      algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) ((dPj L a b D hs j) ^ n) = 1 := by
    have hmk : invdn * algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) ((dPbarj L a b D hs j) ^ n) = 1 := by
      rw [mul_comm]
      exact (IsLocalization.mk'_spec' (R_Ij L a b D hs j) 1
        (⟨(dPbarj L a b D hs j) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (dPbarj L a b D hs j))).trans (map_one _)
    have hmap := congrArg (ϖjRingHom L a b D hs j) hmk
    rw [map_mul, map_one] at hmap
    have hcomp : ϖjRingHom L a b D hs j
        (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) ((dPbarj L a b D hs j) ^ n)) =
        algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) ((dPj L a b D hs j) ^ n) := by
      rw [ϖjRingHom_algebraMap]
      rfl
    rwa [hcomp] at hmap
  have hz_eq : z = ϖjRingHom L a b D hs j invdn *
      algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r := by
    have hu : IsUnit (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) ((dPj L a b D hs j) ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j)).pow n
    apply hu.mul_right_cancel
    calc z * algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) ((dPj L a b D hs j) ^ n)
        = algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r := hz
      _ = 1 * algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r := by rw [one_mul]
      _ = (ϖjRingHom L a b D hs j invdn *
            algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r) *
            algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) ((dPj L a b D hs j) ^ n) := by
          rw [← hinvdn_map]; ring
  rw [hz_eq, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have hterm : ϖjRingHom L a b D hs j invdn *
        algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (c x • (x : R_Pj L a b D hs j)) =
      (invdn * algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) (c x)) •
        algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (x : R_Pj L a b D hs j) := by
    change ϖjRingHom L a b D hs j invdn *
        algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) ((c x).1 * x.1) =
      ϖjRingHom L a b D hs j (invdn * algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) (c x)) *
        algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) x.1
    rw [map_mul, map_mul, mul_assoc]
    congr 2
    simp [ϖjRingHom, ϖBarjRingHom]
  rw [hterm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ x.2)))




lemma isPushout_localizationSquare_j (j : ℕ) :
    IsPushout
      (CommRingCat.ofHom (ϖBarjRingHom (k := k) L a b D hs j))
      (CommRingCat.ofHom (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j)))
      (CommRingCat.ofHom (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)))
      (CommRingCat.ofHom (ϖjRingHom L a b D hs j)) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk ?_ ?_ ?_ ?_ ?_)
  · apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    change algebraMap _ _ (ϖBarjRingHom L a b D hs j r) =
      ϖjRingHom L a b D hs j (algebraMap _ _ r)
    rw [ϖjRingHom_algebraMap]
  · intro s
    let fP : R_Pj L a b D hs j →+* s.pt := s.inl.hom
    let fI : R_Ij L a b D hs j →+* s.pt := s.inr.hom
    have hsq : ∀ r : R_Pbarj L a b D hs j,
        fP (ϖBarjRingHom L a b D hs j r) = fI (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) r) :=
      fun r ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
    have hud : IsUnit (fP (dPj L a b D hs j)) := by
      change IsUnit (fP (ϖBarjRingHom L a b D hs j (dPbarj L a b D hs j)))
      rw [hsq]
      exact (IsLocalization.Away.algebraMap_isUnit (dPbarj L a b D hs j)).map fI
    exact CommRingCat.ofHom (IsLocalization.Away.lift (dPj L a b D hs j) hud)
  · intro s
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    simp
  · intro s
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (dPbarj L a b D hs j))
    apply RingHom.ext; intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    rw [ϖjRingHom_algebraMap, IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
  · intro s m hml _
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (dPj L a b D hs j))
    apply RingHom.ext; intro r
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hml) r






def WpolyBase : (CoordX0 k L)[X] :=
  ∑ ℓ : Fin L.1, Polynomial.monomial ℓ.1 (MvPolynomial.X (Sum.inl ℓ))



def FpolyBase (i : Fin s) : (CoordX0 k L)[X] :=
  (a i).map (MvPolynomial.C : k →+* CoordX0 k L) * WpolyBase (k := k) L +
    (b i).map (MvPolynomial.C : k →+* CoordX0 k L)


def GpolyBase (i : Fin s) : (CoordX0 k L)[X] :=
  (FpolyBase L a b i).derivative + (a i).map (MvPolynomial.C : k →+* CoordX0 k L) *
    ∑ m : Fin L.2, Polynomial.monomial m.1 (MvPolynomial.X (Sum.inr m))

lemma map_FpolyBase_inl (j : ℕ) (i : Fin s) :
    (FpolyBase (k := k) L a b i).map (MvPolynomial.rename Sum.inl : CoordX0 k L →ₐ[k] AmbPoly0 k L j).toRingHom =
      Fpoly0Poly (k := k) (L := L) (j := j) a b i := by
  have hC : (MvPolynomial.rename (Sum.inl : (Fin L.1 ⊕ Fin L.2) → (Fin L.1 ⊕ Fin L.2) ⊕ Fin j) : CoordX0 k L →ₐ[k] AmbPoly0 k L j).toRingHom.comp
      (MvPolynomial.C : k →+* CoordX0 k L) = (MvPolynomial.C : k →+* AmbPoly0 k L j) := by
    ext c; simp
  have hW : (WpolyBase (k := k) L).map (MvPolynomial.rename (Sum.inl : (Fin L.1 ⊕ Fin L.2) → (Fin L.1 ⊕ Fin L.2) ⊕ Fin j)).toRingHom =
      Wpoly0Poly (k := k) L j := by
    simp [WpolyBase, Wpoly0Poly, Polynomial.map_sum, Polynomial.map_monomial]
  simp only [FpolyBase, Fpoly0Poly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hC, hW]


lemma monic_scale_FpolyBase (i : Fin s)
    (hb : b i ≠ 0) (hdeg : a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree) :
    (Polynomial.C (MvPolynomial.C (b i).leadingCoeff⁻¹ : CoordX0 k L) *
      FpolyBase (k := k) L a b i).Monic := by
  let emb : k →+* CoordX0 k L := MvPolynomial.C
  have hemb : Function.Injective emb := MvPolynomial.C_injective ((Fin L.1 ⊕ Fin L.2)) k
  have hbm : (Polynomial.C (emb (b i).leadingCoeff⁻¹) * (b i).map emb).Monic := by
    rw [← Polynomial.map_C, ← Polynomial.map_mul]
    have hmon : (Polynomial.C (b i).leadingCoeff⁻¹ * b i).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hb)]
    exact hmon.map emb
  have hdeg_b : (Polynomial.C (emb (b i).leadingCoeff⁻¹) * (b i).map emb).natDegree = (b i).natDegree := by
    rw [← Polynomial.map_C, ← Polynomial.map_mul, Polynomial.natDegree_map_eq_of_injective hemb,
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb))]
  rw [FpolyBase, mul_add]
  rcases hdeg with ha0 | hlt
  · simpa [ha0] using hbm
  · have hdeg_aW : ((Polynomial.C (emb (b i).leadingCoeff⁻¹) *
        ((a i).map emb * WpolyBase (k := k) L))).degree <
        (Polynomial.C (emb (b i).leadingCoeff⁻¹) * (b i).map emb).degree := by
      rw [Polynomial.degree_eq_natDegree hbm.ne_zero, hdeg_b]
      by_cases hW0 : WpolyBase (k := k) L = 0
      · simp [hW0]
      by_cases ha_eq0 : a i = 0
      · simp [ha_eq0]
      have hLpos : 0 < L.1 := by
        by_contra hL0
        have : L.1 = 0 := by omega
        obtain ⟨l, r⟩ := L
        change l = 0 at this
        subst l
        exact hW0 (by simp [WpolyBase])
      have hdegW : (WpolyBase (k := k) L).natDegree < L.1 := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hW0]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (L.1 : WithBot ℕ) from WithBot.bot_lt_coe L.1)).mpr ?_
        intro ℓ _
        exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (WithBot.coe_lt_coe.mpr ℓ.2)
      have hdegA : ((a i).map emb).natDegree = (a i).natDegree :=
        Polynomial.natDegree_map_eq_of_injective hemb (a i)
      have hcne : emb (b i).leadingCoeff⁻¹ ≠ 0 := by
        intro h0
        have : (b i).leadingCoeff⁻¹ = 0 := hemb (h0.trans (map_zero emb).symm)
        exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb) this
      calc (Polynomial.C (emb (b i).leadingCoeff⁻¹) * ((a i).map emb * WpolyBase (k := k) L)).degree
          = ((a i).map emb * WpolyBase (k := k) L).degree := Polynomial.degree_C_mul hcne
        _ ≤ ((a i).map emb).degree + (WpolyBase (k := k) L).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ ((a i).map emb).natDegree + (WpolyBase (k := k) L).natDegree :=
            (add_le_add Polynomial.degree_le_natDegree Polynomial.degree_le_natDegree)
        _ < ((b i).natDegree : WithBot ℕ) := by
            rw [hdegA]
            exact_mod_cast (show (a i).natDegree + (WpolyBase (k := k) L).natDegree < (b i).natDegree by omega)
    rw [add_comm]
    exact hbm.add_of_left hdeg_aW




def annihilatingMonicPoly : (CoordX0 k L)[X] :=
  (∏ i : Fin s, Polynomial.C (MvPolynomial.C (b i).leadingCoeff⁻¹ : CoordX0 k L) *
    FpolyBase (k := k) L a b i) *
  (Polynomial.C (MvPolynomial.C D.leadingCoeff⁻¹ : CoordX0 k L) *
    D.map (MvPolynomial.C : k →+* CoordX0 k L))


lemma annihilatingMonicPoly_monic
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    (annihilatingMonicPoly (k := k) L a b D).Monic := by
  refine Polynomial.Monic.mul ?_ ?_
  · exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦
      monic_scale_FpolyBase L a b i (hb i) (hdeg i)
  · rw [← Polynomial.map_C, ← Polynomial.map_mul]
    have hmon : (Polynomial.C D.leadingCoeff⁻¹ * D).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hD)]
    exact hmon.map MvPolynomial.C


lemma eval₂_annihilatingMonicPoly_eq_zero (j : ℕ) (ν : Fin j) :
    (annihilatingMonicPoly (k := k) L a b D).eval₂
      (baseToQuot (k := k) L a b D hs j) (xPj L a b D hs j ν) = 0 := by

  let emb : CoordX0 k L →+* AmbPoly0 k L j := (MvPolynomial.rename Sum.inl).toRingHom
  have hbase : baseToQuot (k := k) L a b D hs j = (Ideal.Quotient.mk _).comp emb := rfl
  rw [hbase, xPj, ← Polynomial.hom_eval₂]
  change Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine le_iSup (markIdeal0Poly L a b D hs j) ν ?_
  rw [annihilatingMonicPoly, Polynomial.eval₂_mul]
  change (Polynomial.eval₂RingHom emb (MvPolynomial.X (Sum.inr ν)) (∏ i : Fin s, _)) * _ ∈ _
  rw [map_prod]; simp only [Polynomial.coe_eval₂RingHom]

  dsimp only [markIdeal0Poly]
  refine ⟨Ideal.mul_mem_right _ _ ?_, Ideal.mul_mem_left _ _ ?_⟩
  · rw [Ideal.mem_iInf]
    intro i
    have hFi : ((Polynomial.C (MvPolynomial.C (b i).leadingCoeff⁻¹ : CoordX0 k L) *
          FpolyBase (k := k) L a b i).eval₂ emb (MvPolynomial.X (Sum.inr ν))) ∈
        Ideal.span (Set.insert
          ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
          {(Gpoly0Poly (k := k) (L := L) (j := j) a b i).eval
            (MvPolynomial.X (Sum.inr ν))}) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_eq_eval_map, map_FpolyBase_inl]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun r : Fin s ↦ (Polynomial.C (MvPolynomial.C (b r).leadingCoeff⁻¹ : CoordX0 k L) *
        FpolyBase (k := k) L a b r).eval₂ emb (MvPolynomial.X (Sum.inr ν)))
      (Finset.mem_univ i)
    rw [← hsplit]
    exact Ideal.mul_mem_right _ _ hFi
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
    have hC : emb.comp (MvPolynomial.C : k →+* CoordX0 k L) = MvPolynomial.C := by
      ext c; simp [emb]
    rw [hC]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))




lemma finite_baseToQuot_j (j : ℕ)
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    (baseToQuot (k := k) L a b D hs j).Finite := by
  let _ : Algebra (CoordX0 k L) (R_Pj L a b D hs j) := (baseToQuot L a b D hs j).toAlgebra
  change Module.Finite (CoordX0 k L) (R_Pj L a b D hs j)
  have htop : Algebra.adjoin (CoordX0 k L) (Set.range (xPj L a b D hs j)) = ⊤ := by
    rw [eq_top_iff]
    intro r htop_r
    clear htop_r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) (MvPolynomial.C c) =
          algebraMap (CoordX0 k L) (R_Pj L a b D hs j) (MvPolynomial.C c) := by
        change _ = baseToQuot L a b D hs j (MvPolynomial.C c)
        simp [baseToQuot]
      rw [hc]; exact Subalgebra.algebraMap_mem _ _
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂
    | mul_X p v hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      rcases v with ℓ | ν
      · have hℓ : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs j) (MvPolynomial.X (Sum.inl ℓ)) =
            algebraMap (CoordX0 k L) (R_Pj L a b D hs j) (MvPolynomial.X ℓ) := by
          change _ = baseToQuot L a b D hs j (MvPolynomial.X ℓ)
          simp [baseToQuot]
        rw [hℓ]; exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin ⟨ν, rfl⟩
  have hfg : (Algebra.adjoin (CoordX0 k L) (Set.range (xPj L a b D hs j))).toSubmodule.FG :=
    fg_adjoin_of_finite (Set.finite_range _) (by
      rintro _ ⟨ν, rfl⟩
      exact ⟨annihilatingMonicPoly L a b D, annihilatingMonicPoly_monic L a b D hb hdeg hD,
        eval₂_annihilatingMonicPoly_eq_zero L a b D hs j ν⟩)
  rw [Module.finite_def]
  rwa [htop] at hfg




lemma finite_qBarjRingHom_j (j : ℕ)
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    (qBarjRingHom (k := k) L a b D hs j).Finite := by
  let _ : Algebra (CoordX0 k L) (R_Pj L a b D hs j) := (baseToQuot L a b D hs j).toAlgebra
  let _ : Algebra (CoordX0 k L) (R_Pbarj L a b D hs j) := (qBarjRingHom L a b D hs j).toAlgebra
  have _ : Module.Finite (CoordX0 k L) (R_Pj L a b D hs j) :=
    finite_baseToQuot_j L a b D hs j hb hdeg hD
  have _ : IsNoetherian (CoordX0 k L) (R_Pj L a b D hs j) :=
    isNoetherian_of_isNoetherianRing_of_finite (CoordX0 k L) (R_Pj L a b D hs j)
  let emb : R_Pbarj L a b D hs j →ₗ[CoordX0 k L] R_Pj L a b D hs j :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _ : IsNoetherian (CoordX0 k L) (R_Pbarj L a b D hs j) :=
    isNoetherian_of_injective emb Subtype.val_injective
  exact Module.Finite.of_fg_top (IsNoetherian.noetherian ⊤)





abbrev P_gwx_j (j : ℕ) : Scheme.{u} := Spec (.of (R_Pj (k := k) L a b D hs j))
abbrev U_gwx_j (j : ℕ) : Scheme.{u} := Spec (.of (R_Uj (k := k) L a b D hs j))
abbrev Pbar_gwx_j (j : ℕ) : Scheme.{u} := Spec (.of (R_Pbarj (k := k) L a b D hs j))
abbrev I_gwx_j (j : ℕ) : Scheme.{u} := Spec (.of (R_Ij (k := k) L a b D hs j))


def q_gwx_j (j : ℕ) : P_gwx_j L a b D hs j ⟶ Y_gwx (k := k) (L := L) :=
  Spec.map (CommRingCat.ofHom (baseToQuot L a b D hs j))


def qbar_gwx_j (j : ℕ) : Pbar_gwx_j L a b D hs j ⟶ Y_gwx (k := k) (L := L) :=
  Spec.map (CommRingCat.ofHom (qBarjRingHom L a b D hs j))


def ϖbar_gwx_j (j : ℕ) : P_gwx_j L a b D hs j ⟶ Pbar_gwx_j L a b D hs j :=
  Spec.map (CommRingCat.ofHom (ϖBarjRingHom L a b D hs j))


def ϖ_gwx_j (j : ℕ) : U_gwx_j L a b D hs j ⟶ I_gwx_j L a b D hs j :=
  Spec.map (CommRingCat.ofHom (ϖjRingHom L a b D hs j))


def jU_gwx_j (j : ℕ) : U_gwx_j L a b D hs j ⟶ P_gwx_j L a b D hs j :=
  Spec.map (CommRingCat.ofHom (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)))


def jI_gwx_j (j : ℕ) : I_gwx_j L a b D hs j ⟶ Pbar_gwx_j L a b D hs j :=
  Spec.map (CommRingCat.ofHom (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j)))


def σP_gwx_j (j : ℕ) (g : Equiv.Perm (Fin j)) : P_gwx_j L a b D hs j ⟶ P_gwx_j L a b D hs j :=
  Spec.map (CommRingCat.ofHom (σPjRingHom L a b D hs j g))


def σU_gwx_j (j : ℕ) (g : Equiv.Perm (Fin j)) : U_gwx_j L a b D hs j ⟶ U_gwx_j L a b D hs j :=
  Spec.map (CommRingCat.ofHom (σUjRingHom L a b D hs j g))



def π_gwx_j (j : ℕ) (i : Fin (j + 1)) : P_gwx_j L a b D hs (j + 1) ⟶ P_gwx_j L a b D hs j :=
  Spec.map (CommRingCat.ofHom (reindexQuotRingHom L a b D hs i.succAbove))



def Δ_gwx_j (j : ℕ) (e : DiagIdx j) : P_gwx_j L a b D hs j ⟶ P_gwx_j L a b D hs (j + 1) :=
  Spec.map (CommRingCat.ofHom (reindexQuotRingHom L a b D hs (collapseFin e)))


lemma Δ_gwx_j_comp_π_second (j : ℕ) (e : DiagIdx j) :
    Δ_gwx_j L a b D hs j e ≫ π_gwx_j L a b D hs j e.1.2 = 𝟙 _ := by
  rw [Δ_gwx_j, π_gwx_j, ← Spec.map_comp, ← Spec.map_id]
  congr 1; apply CommRingCat.hom_ext
  change (reindexQuotRingHom L a b D hs (collapseFin e)).comp
    (reindexQuotRingHom L a b D hs e.1.2.succAbove) = RingHom.id _
  rw [reindexQuotRingHom_comp, collapseFin_comp_succAbove, reindexQuotRingHom_id]


instance isOpenImmersion_jU_gwx_j (j : ℕ) : IsOpenImmersion (jU_gwx_j L a b D hs j) :=
  IsOpenImmersion.of_isLocalization (dPj L a b D hs j)


instance isOpenImmersion_jI_gwx_j (j : ℕ) : IsOpenImmersion (jI_gwx_j L a b D hs j) :=
  IsOpenImmersion.of_isLocalization (dPbarj L a b D hs j)


instance isFinite_ϖbar_gwx_j (j : ℕ) : IsFinite (ϖbar_gwx_j L a b D hs j) := by
  rw [ϖbar_gwx_j, IsFinite.SpecMap_iff]
  exact finite_ϖBarjRingHom L a b D hs j


instance isFinite_ϖ_gwx_j (j : ℕ) : IsFinite (ϖ_gwx_j L a b D hs j) := by
  rw [ϖ_gwx_j, IsFinite.SpecMap_iff]
  exact finite_ϖjRingHom L a b D hs j


instance isFinite_σU_gwx_j (j : ℕ) (g : Equiv.Perm (Fin j)) :
    IsFinite (σU_gwx_j L a b D hs j g) := by
  rw [σU_gwx_j, IsFinite.SpecMap_iff]
  apply RingHom.Finite.of_surjective
  intro z
  refine ⟨σUjRingHom L a b D hs j g⁻¹ z, ?_⟩
  change ((σUjRingHom L a b D hs j g).comp (σUjRingHom L a b D hs j g⁻¹)) z = z
  rw [σUjRingHom_comp, mul_inv_cancel, σUjRingHom_one, RingHom.id_apply]


instance isFinite_Δ_gwx_j (j : ℕ) (e : DiagIdx j) :
    IsFinite (Δ_gwx_j L a b D hs j e) := by
  rw [Δ_gwx_j, IsFinite.SpecMap_iff]
  apply RingHom.Finite.of_surjective
  intro z
  refine ⟨reindexQuotRingHom L a b D hs e.1.2.succAbove z, ?_⟩
  change ((reindexQuotRingHom L a b D hs (collapseFin e)).comp
    (reindexQuotRingHom L a b D hs e.1.2.succAbove)) z = z
  rw [reindexQuotRingHom_comp, collapseFin_comp_succAbove, reindexQuotRingHom_id, RingHom.id_apply]


lemma isFinite_q_gwx_j (j : ℕ)
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    IsFinite (q_gwx_j L a b D hs j) := by
  rw [q_gwx_j, IsFinite.SpecMap_iff]
  exact finite_baseToQuot_j L a b D hs j hb hdeg hD


lemma isFinite_qbar_gwx_j (j : ℕ)
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) :
    IsFinite (qbar_gwx_j L a b D hs j) := by
  rw [qbar_gwx_j, IsFinite.SpecMap_iff]
  exact finite_qBarjRingHom_j L a b D hs j hb hdeg hD


lemma isPullback_gwx_j (j : ℕ) :
    IsPullback (jU_gwx_j L a b D hs j) (ϖ_gwx_j L a b D hs j)
      (ϖbar_gwx_j L a b D hs j) (jI_gwx_j L a b D hs j) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_localizationSquare_j L a b D hs j)


lemma ϖbar_comp_qbar_j (j : ℕ) :
    ϖbar_gwx_j L a b D hs j ≫ qbar_gwx_j L a b D hs j = q_gwx_j L a b D hs j := by
  rw [ϖbar_gwx_j, qbar_gwx_j, q_gwx_j, ← Spec.map_comp]; congr 1


lemma σU_comp_ϖ_j (j : ℕ) (g : Equiv.Perm (Fin j)) :
    σU_gwx_j L a b D hs j g ≫ ϖ_gwx_j L a b D hs j = ϖ_gwx_j L a b D hs j := by
  rw [σU_gwx_j, ϖ_gwx_j, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext
  exact σUjRingHom_comp_ϖjRingHom L a b D hs j g


lemma σP_comp_ϖbar_j (j : ℕ) (g : Equiv.Perm (Fin j)) :
    σP_gwx_j L a b D hs j g ≫ ϖbar_gwx_j L a b D hs j = ϖbar_gwx_j L a b D hs j := by
  rw [σP_gwx_j, ϖbar_gwx_j, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext r; exact r.2 g


lemma σU_comp_jU_j (j : ℕ) (g : Equiv.Perm (Fin j)) :
    σU_gwx_j L a b D hs j g ≫ jU_gwx_j L a b D hs j =
      jU_gwx_j L a b D hs j ≫ σP_gwx_j L a b D hs j g := by
  rw [σU_gwx_j, jU_gwx_j, σP_gwx_j, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  simp [σUjRingHom]


lemma π_comp_q_j (j : ℕ) (i : Fin (j + 1)) :
    π_gwx_j L a b D hs j i ≫ q_gwx_j L a b D hs j = q_gwx_j L a b D hs (j + 1) := by
  rw [π_gwx_j, q_gwx_j, q_gwx_j, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext
  exact reindexQuotRingHom_comp_base L a b D hs i.succAbove





lemma reindexQuotRingHom_xPj {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) (ν : Fin j₁) :
    reindexQuotRingHom (k := k) L a b D hs f (xPj L a b D hs j₁ ν) = xPj L a b D hs j₂ (f ν) := by
  simp [reindexQuotRingHom, xPj, reindexAmbPoly0]


lemma disjoint_jU_Δ_gwx_j (j : ℕ) (e : DiagIdx j) :
    Disjoint (Set.range (jU_gwx_j L a b D hs (j + 1)).base)
      (Set.range (Δ_gwx_j L a b D hs j e).base) := by
  rw [Set.disjoint_left]
  rintro x ⟨u, hu⟩ ⟨z, hz⟩
  have h1 : dPj L a b D hs (j + 1) ∈ x.asIdeal := by
    rw [← hz]
    change reindexQuotRingHom L a b D hs (collapseFin e) (dPj L a b D hs (j + 1)) ∈ z.asIdeal
    have hzero : reindexQuotRingHom L a b D hs (collapseFin e) (dPj L a b D hs (j + 1)) = 0 := by
      rw [dPj, map_prod]
      refine Finset.prod_eq_zero (i := e.1) (by simp [Finset.mem_offDiag, ne_of_lt e.2]) ?_
      rw [map_sub, reindexQuotRingHom_xPj, reindexQuotRingHom_xPj, collapseFin_eq_at_pair, sub_self]
    rw [hzero]
    exact z.asIdeal.zero_mem
  have h2 : dPj L a b D hs (j + 1) ∉ x.asIdeal := by
    rw [← hu]
    intro hmem
    have hu_unit : IsUnit (algebraMap (R_Pj L a b D hs (j + 1)) (R_Uj L a b D hs (j + 1))
        (dPj L a b D hs (j + 1))) :=
      IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs (j + 1))
    exact u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem u.asIdeal hmem hu_unit)
  exact h2 h1


lemma lift_outside_jU_gwx_j (j : ℕ) (x : P_gwx_j L a b D hs (j + 1))
    (hx : ((P_gwx_j L a b D hs (j + 1)).algClosurePoint x).base (IsLocalRing.closedPoint _) ∉
      Set.range (jU_gwx_j L a b D hs (j + 1)).base) :
    ∃ (e : DiagIdx j)
      (t : Spec (.of (AlgebraicClosure ((P_gwx_j L a b D hs (j + 1)).residueField x))) ⟶
        P_gwx_j L a b D hs j),
      t ≫ Δ_gwx_j L a b D hs j e = (P_gwx_j L a b D hs (j + 1)).algClosurePoint x := by
  let Ω := AlgebraicClosure ((P_gwx_j L a b D hs (j + 1)).residueField x)
  let sPt := (P_gwx_j L a b D hs (j + 1)).algClosurePoint x
  let φ : R_Pj L a b D hs (j + 1) →+* Ω := (Scheme.Spec.preimage sPt).unop.hom
  have hsPt : Spec.map (CommRingCat.ofHom φ) = sPt := Scheme.Spec.map_preimage sPt
  have hφd : φ (dPj L a b D hs (j + 1)) = 0 := by
    by_contra hne
    have hu : IsUnit (φ (dPj L a b D hs (j + 1))) := isUnit_iff_ne_zero.mpr hne
    let φU : R_Uj L a b D hs (j + 1) →+* Ω := IsLocalization.Away.lift (dPj L a b D hs (j + 1)) hu
    let uPt : Spec (.of Ω) ⟶ U_gwx_j L a b D hs (j + 1) := Spec.map (CommRingCat.ofHom φU)
    have hfac : uPt ≫ jU_gwx_j L a b D hs (j + 1) = sPt := by
      dsimp only [uPt]; rw [← hsPt, jU_gwx_j, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      simp [φU]
    refine hx ⟨uPt.base (IsLocalRing.closedPoint _), ?_⟩
    exact congrArg (fun f : Spec (.of Ω) ⟶ P_gwx_j L a b D hs (j + 1) ↦
      f.base (IsLocalRing.closedPoint _)) hfac
  rw [dPj, map_prod, Finset.prod_eq_zero_iff] at hφd
  obtain ⟨⟨p₁, p₂⟩, hp_mem, hp_eq⟩ := hφd
  rw [Finset.mem_offDiag] at hp_mem
  have hφeq : φ (xPj L a b D hs (j + 1) p₁) = φ (xPj L a b D hs (j + 1) p₂) :=
    sub_eq_zero.mp (by rwa [← map_sub])
  have hex_lt : ∃ e : DiagIdx j, φ (xPj L a b D hs (j + 1) e.1.1) = φ (xPj L a b D hs (j + 1) e.1.2) := by
    rcases lt_or_gt_of_ne hp_mem.2.2 with hlt | hgt
    · exact ⟨⟨(p₁, p₂), hlt⟩, hφeq⟩
    · exact ⟨⟨(p₂, p₁), hgt⟩, hφeq.symm⟩
  obtain ⟨e, heq⟩ := hex_lt
  let φZ : R_Pj L a b D hs j →+* Ω :=
    φ.comp (reindexQuotRingHom L a b D hs e.1.2.succAbove)
  refine ⟨e, Spec.map (CommRingCat.ofHom φZ), ?_⟩
  change Spec.map (CommRingCat.ofHom φZ) ≫ Δ_gwx_j L a b D hs j e = sPt
  rw [← hsPt, Δ_gwx_j, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext
  ext v
  · simp [φZ, reindexQuotRingHom, reindexAmbPoly0]
  · rcases v with ℓ | m
    · simp [φZ, reindexQuotRingHom, reindexAmbPoly0]
    · simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom, φZ]
      change φ (reindexQuotRingHom L a b D hs e.1.2.succAbove
          (reindexQuotRingHom L a b D hs (collapseFin e) (xPj L a b D hs (j + 1) m))) =
        φ (xPj L a b D hs (j + 1) m)
      rw [reindexQuotRingHom_xPj, reindexQuotRingHom_xPj]
      by_cases hmb : m = e.1.2
      · subst hmb
        have h1 : e.1.2.succAbove (collapseFin e e.1.2) = e.1.1 := by
          ext
          simp only [collapseFin, ↓reduceDIte]
          have hlt : (⟨e.1.1.1, lt_of_lt_of_le e.2 (Nat.le_of_lt_succ e.1.2.2)⟩ : Fin j).castSucc < e.1.2 := e.2
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          rfl
        rw [h1, heq]
      · have h1 : e.1.2.succAbove (collapseFin e m) = m := by
          ext
          simp only [collapseFin, hmb, ↓reduceDIte]
          by_cases hlt : m.1 < e.1.2.1
          · simp only [hlt, ↓reduceDIte]
            have hlt' : (⟨m.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ e.1.2.2)⟩ : Fin j).castSucc < e.1.2 := hlt
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
            rfl
          · simp only [hlt, ↓reduceDIte]
            have hgt : e.1.2.1 < m.1 := lt_of_le_of_ne (le_of_not_gt hlt) (fun h ↦ hmb (Fin.ext h.symm))
            have hle : e.1.2 ≤ (⟨m.1 - 1, by have := m.2; omega⟩ : Fin j).castSucc := by
              change e.1.2.1 ≤ m.1 - 1; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            simp; omega
        rw [h1]



set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 125000 in
lemma exists_lift_ϖ_gwx_j {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (j : ℕ) (iPt : Spec (.of Ω) ⟶ I_gwx_j L a b D hs j) :
    ∃ u : Spec (.of Ω) ⟶ U_gwx_j L a b D hs j, u ≫ ϖ_gwx_j L a b D hs j = iPt := by
  classical
  let φI : R_Ij L a b D hs j →+* Ω := (Scheme.Spec.preimage iPt).unop.hom
  have hiPt : Spec.map (CommRingCat.ofHom φI) = iPt := Scheme.Spec.map_preimage iPt
  let ψ : R_Pbarj L a b D hs j →+* Ω :=
    φI.comp (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j))
  let _ : Algebra (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) := (ϖBarjRingHom L a b D hs j).toAlgebra
  have _ : Module.Finite (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) :=
    finite_ϖBarjRingHom L a b D hs j
  have hint : Algebra.IsIntegral (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) :=
    Algebra.IsIntegral.of_finite _ _
  have hinj : Function.Injective (algebraMap (R_Pbarj L a b D hs j) (R_Pj L a b D hs j)) :=
    Subtype.val_injective
  let P : Ideal (R_Pbarj L a b D hs j) := RingHom.ker ψ
  have _ : P.IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQprime, hQover⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := R_Pbarj L a b D hs j) (S := R_Pj L a b D hs j) P ⊥
      (by simp [Ideal.comap_bot_of_injective _ hinj])
  have _ : Q.IsPrime := hQprime
  let ψbar : R_Pbarj L a b D hs j ⧸ P →+* Ω := Ideal.Quotient.lift P ψ (fun _ h ↦ h)
  have hψbar_inj : Function.Injective ψbar := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha
  let inc : R_Pbarj L a b D hs j ⧸ P →+* R_Pj L a b D hs j ⧸ Q :=
    Ideal.quotientMap Q (algebraMap (R_Pbarj L a b D hs j) (R_Pj L a b D hs j)) (by rw [← hQover])
  have hinc_inj : Function.Injective inc := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hQover, Ideal.under_def, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (by change Ideal.Quotient.mk Q (algebraMap (R_Pbarj L a b D hs j) (R_Pj L a b D hs j) r) = 0; exact ha)
  let KP := FractionRing (R_Pbarj L a b D hs j ⧸ P)
  let KQ := FractionRing (R_Pj L a b D hs j ⧸ Q)
  let ψK : KP →+* Ω := IsLocalization.lift (M := nonZeroDivisors (R_Pbarj L a b D hs j ⧸ P)) (g := ψbar)
    (fun y ↦ isUnit_iff_ne_zero.mpr (fun hy ↦ mem_nonZeroDivisors_iff_ne_zero.mp y.2
      (hψbar_inj (hy.trans (map_zero ψbar).symm))))
  let incK : KP →+* KQ := IsLocalization.map KQ inc
    (show nonZeroDivisors (R_Pbarj L a b D hs j ⧸ P) ≤ Submonoid.comap inc (nonZeroDivisors (R_Pj L a b D hs j ⧸ Q)) from
      fun y hy ↦ by
        rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
        rw [mem_nonZeroDivisors_iff_ne_zero] at hy
        exact fun h ↦ hy (hinc_inj (h.trans (map_zero inc).symm)))
  let _ : Algebra KP KQ := incK.toAlgebra
  let _ : Algebra KP Ω := ψK.toAlgebra
  have halg : Algebra.IsAlgebraic KP KQ := by
    let _ : Algebra (R_Pbarj L a b D hs j ⧸ P) (R_Pj L a b D hs j ⧸ Q) := inc.toAlgebra
    have hfinQ : Module.Finite (R_Pbarj L a b D hs j ⧸ P) (R_Pj L a b D hs j ⧸ Q) := by
      obtain ⟨sP, hsP⟩ := Module.finite_def.mp ‹Module.Finite (R_Pbarj L a b D hs j) (R_Pj L a b D hs j)›
      rw [Module.finite_def]
      refine ⟨sP.image (Ideal.Quotient.mk Q), ?_⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hmem : r ∈ Submodule.span (R_Pbarj L a b D hs j) (sP : Set (R_Pj L a b D hs j)) := by
        rw [hsP]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun y _ ↦ ?_
      have ht : Ideal.Quotient.mk Q (c y • (y : R_Pj L a b D hs j)) =
          (Ideal.Quotient.mk P (c y)) • Ideal.Quotient.mk Q (y : R_Pj L a b D hs j) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
      rw [ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ y.2)))
    have hfinK : Module.Finite KP KQ := by
      obtain ⟨sQ, hsQ⟩ := Module.finite_def.mp hfinQ
      rw [Module.finite_def]
      refine ⟨sQ.image (algebraMap (R_Pj L a b D hs j ⧸ Q) KQ), ?_⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨aQ, bQ⟩, hbQ⟩ := IsLocalization.surj (nonZeroDivisors (R_Pj L a b D hs j ⧸ Q)) z
      have hintQ : IsIntegral (R_Pbarj L a b D hs j ⧸ P) bQ.1 :=
        (Algebra.IsIntegral.of_finite (R_Pbarj L a b D hs j ⧸ P) (R_Pj L a b D hs j ⧸ Q)).isIntegral bQ.1
      obtain ⟨p, hp_monic, hp_eval⟩ := hintQ
      have hconst : ∃ c0 : R_Pbarj L a b D hs j ⧸ P, c0 ≠ 0 ∧ ∃ r0 : R_Pj L a b D hs j ⧸ Q,
          inc c0 = bQ.1 * r0 := by
        have hex : ∃ n : ℕ, ∃ q : (R_Pbarj L a b D hs j ⧸ P)[X], q ≠ 0 ∧ q.natDegree = n ∧
            Polynomial.aeval bQ.1 q = 0 := ⟨p.natDegree, p, hp_monic.ne_zero, rfl, hp_eval⟩
        let n := Nat.find hex
        obtain ⟨q, hq0, hqn, hqev⟩ := Nat.find_spec hex
        have hc0 : q.coeff 0 ≠ 0 := by
          intro h0
          obtain ⟨q', rfl⟩ := Polynomial.X_dvd_iff.mpr h0
          have hq'0 : q' ≠ 0 := fun h ↦ hq0 (by simp [h])
          have hq'ev : Polynomial.aeval bQ.1 q' = 0 := by
            rw [map_mul, Polynomial.aeval_X] at hqev
            exact (mul_eq_zero.mp hqev).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp bQ.2)
          have hdeg : q'.natDegree < n := by
            change q'.natDegree < Nat.find hex
            rw [← hqn, Polynomial.natDegree_X_mul hq'0]; omega
          exact Nat.find_min hex hdeg ⟨q', hq'0, rfl, hq'ev⟩
        refine ⟨-q.coeff 0, neg_ne_zero.mpr hc0, Polynomial.aeval bQ.1 (q.divX), ?_⟩
        have hsplit : q = Polynomial.X * q.divX + Polynomial.C (q.coeff 0) :=
          (Polynomial.X_mul_divX_add q).symm
        have h0 := hqev
        rw [hsplit, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_left h0).symm
      obtain ⟨c0, hc0, r0, hr0⟩ := hconst
      have hmem : aQ * r0 ∈ Submodule.span (R_Pbarj L a b D hs j ⧸ P) (sQ : Set _) := by
        rw [hsQ]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hmem
      obtain ⟨cf, hcf⟩ := hmem
      let c0inv : KP := (algebraMap (R_Pbarj L a b D hs j ⧸ P) KP c0)⁻¹
      have hz_eq : z = incK c0inv * algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (aQ * r0) := by
        have hne2 : algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (inc c0) ≠ 0 := by
          simpa [map_zero] using (IsFractionRing.injective (R_Pj L a b D hs j ⧸ Q) KQ).ne
            (fun h ↦ hc0 (hinc_inj (h.trans (map_zero inc).symm)))
        have hmul_inv : incK c0inv * algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (inc c0) = 1 := by
          have : algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (inc c0) =
              incK (algebraMap (R_Pbarj L a b D hs j ⧸ P) KP c0) := by
            simp [incK, IsLocalization.map_eq]
          rw [this, ← map_mul, inv_mul_cancel₀, map_one]
          rw [← map_zero (algebraMap (R_Pbarj L a b D hs j ⧸ P) KP)]
          exact (IsFractionRing.injective (R_Pbarj L a b D hs j ⧸ P) KP).ne hc0
        apply mul_right_cancel₀ hne2
        calc z * algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (inc c0)
            = (z * algebraMap (R_Pj L a b D hs j ⧸ Q) KQ bQ.1) *
                algebraMap (R_Pj L a b D hs j ⧸ Q) KQ r0 := by rw [hr0, map_mul, mul_assoc]
          _ = algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (aQ * r0) := by rw [hbQ, map_mul]
          _ = (incK c0inv * algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (aQ * r0)) *
                algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (inc c0) := by
              rw [mul_right_comm, hmul_inv, one_mul]
      rw [hz_eq, ← hcf, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun y _ ↦ ?_
      have ht : incK c0inv * algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (cf y • y.1) =
          (c0inv * algebraMap (R_Pbarj L a b D hs j ⧸ P) KP (cf y)) •
            algebraMap (R_Pj L a b D hs j ⧸ Q) KQ y.1 := by
        change incK c0inv * algebraMap (R_Pj L a b D hs j ⧸ Q) KQ (inc (cf y) * y.1) =
          incK (c0inv * algebraMap (R_Pbarj L a b D hs j ⧸ P) KP (cf y)) *
            algebraMap (R_Pj L a b D hs j ⧸ Q) KQ y.1
        rw [map_mul, map_mul, mul_assoc]
        congr 2
        simp [incK, IsLocalization.map_eq]
      rw [ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ y.2)))
    exact Algebra.IsAlgebraic.of_finite KP KQ
  let liftAlg : KQ →ₐ[KP] Ω := IsAlgClosed.lift
  let φP : R_Pj L a b D hs j →+* Ω :=
    liftAlg.toRingHom.comp ((algebraMap (R_Pj L a b D hs j ⧸ Q) KQ).comp (Ideal.Quotient.mk Q))
  have hφP_ext : φP.comp (ϖBarjRingHom L a b D hs j) = ψ := by
    ext r
    simp only [RingHom.comp_apply, φP]
    have h1 : (algebraMap (R_Pj L a b D hs j ⧸ Q) KQ) (Ideal.Quotient.mk Q (ϖBarjRingHom L a b D hs j r)) =
        incK (algebraMap (R_Pbarj L a b D hs j ⧸ P) KP (Ideal.Quotient.mk P r)) := by
      have hinc_eq : inc (Ideal.Quotient.mk P r) = Ideal.Quotient.mk Q (ϖBarjRingHom L a b D hs j r) := rfl
      rw [← hinc_eq]
      exact (IsLocalization.map_eq _ _).symm
    rw [h1]
    have h2 := liftAlg.commutes (algebraMap (R_Pbarj L a b D hs j ⧸ P) KP (Ideal.Quotient.mk P r))
    change liftAlg (algebraMap KP KQ (algebraMap (R_Pbarj L a b D hs j ⧸ P) KP (Ideal.Quotient.mk P r))) = ψ r
    rw [h2]
    change ψK (algebraMap (R_Pbarj L a b D hs j ⧸ P) KP (Ideal.Quotient.mk P r)) = ψ r
    rw [IsLocalization.lift_eq]
    rfl
  have hud : IsUnit (φP (dPj L a b D hs j)) := by
    change IsUnit ((φP.comp (ϖBarjRingHom L a b D hs j)) (dPbarj L a b D hs j))
    rw [hφP_ext]
    exact (IsLocalization.Away.algebraMap_isUnit (dPbarj L a b D hs j)).map φI
  let φU : R_Uj L a b D hs j →+* Ω := IsLocalization.Away.lift (dPj L a b D hs j) hud
  refine ⟨Spec.map (CommRingCat.ofHom φU), ?_⟩
  change Spec.map (CommRingCat.ofHom φU) ≫ ϖ_gwx_j L a b D hs j = iPt
  rw [← hiPt, ϖ_gwx_j, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPbarj L a b D hs j))
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, φU]
  rw [ϖjRingHom_algebraMap, IsLocalization.Away.lift_eq]
  exact RingHom.congr_fun hφP_ext r



lemma nonempty_fiber_ϖ_gwx_j (j : ℕ) (x : I_gwx_j L a b D hs j) :
    Nonempty (Scheme.Hom.GeometricFiber (ϖ_gwx_j L a b D hs j) ((I_gwx_j L a b D hs j).algClosurePoint x)) :=
  let ⟨u, hu⟩ := exists_lift_ϖ_gwx_j L a b D hs j ((I_gwx_j L a b D hs j).algClosurePoint x)
  ⟨⟨u, hu⟩⟩




lemma trans_fiber_ϖ_gwx_j (j : ℕ) (x : I_gwx_j L a b D hs j)
    (u₁ u₂ : Scheme.Hom.GeometricFiber (ϖ_gwx_j L a b D hs j) ((I_gwx_j L a b D hs j).algClosurePoint x)) :
    ∃ g : Equiv.Perm (Fin j), u₂.1 = u₁.1 ≫ σU_gwx_j L a b D hs j g := by
  classical
  let Ω := AlgebraicClosure ((I_gwx_j L a b D hs j).residueField x)
  let φ₁ : R_Uj L a b D hs j →+* Ω := (Scheme.Spec.preimage u₁.1).unop.hom
  let φ₂ : R_Uj L a b D hs j →+* Ω := (Scheme.Spec.preimage u₂.1).unop.hom
  have hu₁ : Spec.map (CommRingCat.ofHom φ₁) = u₁.1 := Scheme.Spec.map_preimage u₁.1
  have hu₂ : Spec.map (CommRingCat.ofHom φ₂) = u₂.1 := Scheme.Spec.map_preimage u₂.1
  have hagree_I : φ₁.comp (ϖjRingHom L a b D hs j) = φ₂.comp (ϖjRingHom L a b D hs j) := by
    have hspec : Spec.map (CommRingCat.ofHom (φ₁.comp (ϖjRingHom L a b D hs j))) =
        Spec.map (CommRingCat.ofHom (φ₂.comp (ϖjRingHom L a b D hs j))) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hu₁]
      change u₁.1 ≫ ϖ_gwx_j L a b D hs j = Spec.map (CommRingCat.ofHom (φ₂.comp (ϖjRingHom L a b D hs j)))
      rw [u₁.2, ← u₂.2, ← hu₂]
      change Spec.map (CommRingCat.ofHom φ₂) ≫ Spec.map (CommRingCat.ofHom (ϖjRingHom L a b D hs j)) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.map_injective hspec)
  have hagree_Pbar : ∀ r : R_Pbarj L a b D hs j,
      φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r.1) =
        φ₂ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r.1) := by
    intro r
    have h := RingHom.congr_fun hagree_I (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) r)
    simpa [RingHom.comp_apply, ϖjRingHom, IsLocalization.Away.lift_eq, ϖBarjRingHom] using h

  let r₁ : Fin j → Ω := fun ν ↦ φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν))
  let r₂ : Fin j → Ω := fun ν ↦ φ₂ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν))

  have hr₁_inj : Function.Injective r₁ := by
    intro ν₁ ν₂ h
    by_contra hne
    have h0 : φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) = 0 := by
      change φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
        (∏ p ∈ (Finset.univ : Finset (Fin j)).offDiag, (xPj L a b D hs j p.1 - xPj L a b D hs j p.2))) = 0
      rw [map_prod, map_prod]
      refine Finset.prod_eq_zero (i := (ν₁, ν₂)) (by simp [Finset.mem_offDiag, hne]) ?_
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr h
    have hu : IsUnit (φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j))) :=
      (IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j)).map φ₁
    exact hu.ne_zero h0
  have hr₂_inj : Function.Injective r₂ := by
    intro ν₁ ν₂ h
    by_contra hne
    have h0 : φ₂ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) = 0 := by
      change φ₂ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
        (∏ p ∈ (Finset.univ : Finset (Fin j)).offDiag, (xPj L a b D hs j p.1 - xPj L a b D hs j p.2))) = 0
      rw [map_prod, map_prod]
      refine Finset.prod_eq_zero (i := (ν₁, ν₂)) (by simp [Finset.mem_offDiag, hne]) ?_
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr h
    have hu : IsUnit (φ₂ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j))) :=
      (IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j)).map φ₂
    exact hu.ne_zero h0


  have hpoly_eq : (∏ ν : Fin j, (Polynomial.X - Polynomial.C (r₁ ν))) =
      ∏ ν : Fin j, (Polynomial.X - Polynomial.C (r₂ ν)) := by
    have h1 : (symPolyPbarj L a b D hs j).map
        ((φ₁.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp (ϖBarjRingHom L a b D hs j)) =
        ∏ ν : Fin j, (Polynomial.X - Polynomial.C (r₁ ν)) := by
      rw [← Polynomial.map_map, map_symPolyPbarj, symPolyPj, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      simp [r₁]
    have h2 : (symPolyPbarj L a b D hs j).map
        ((φ₂.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp (ϖBarjRingHom L a b D hs j)) =
        ∏ ν : Fin j, (Polynomial.X - Polynomial.C (r₂ ν)) := by
      rw [← Polynomial.map_map, map_symPolyPbarj, symPolyPj, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      simp [r₂]
    rw [← h1, ← h2]
    congr 1
    ext r
    exact hagree_Pbar r

  have hsub : ∀ ν : Fin j, ∃ μ : Fin j, r₂ ν = r₁ μ := by
    intro ν
    have h0 : (∏ μ : Fin j, (Polynomial.X - Polynomial.C (r₁ μ))).eval (r₂ ν) = 0 := by
      rw [hpoly_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨μ, _, hμ⟩ := h0
    exact ⟨μ, sub_eq_zero.mp (by simpa using hμ)⟩
  choose gFun hgFun using hsub
  have hg_inj : Function.Injective gFun := by
    intro ν₁ ν₂ h
    apply hr₂_inj
    rw [hgFun ν₁, hgFun ν₂, h]
  let g : Equiv.Perm (Fin j) := Equiv.ofBijective gFun (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨g, ?_⟩
  rw [← hu₁, ← hu₂, σU_gwx_j, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPj L a b D hs j))
  apply Ideal.Quotient.ringHom_ext
  ext v
  · have hc := hagree_Pbar ⟨Ideal.Quotient.mk _ (MvPolynomial.C v), fun g' ↦ by
      simp [σPjRingHom, reindexQuotRingHom, reindexAmbPoly0]⟩
    simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      σUjRingHom, IsLocalization.Away.lift_eq]
    have hfix : σPjRingHom L a b D hs j g (Ideal.Quotient.mk _ (MvPolynomial.C v)) =
        Ideal.Quotient.mk _ (MvPolynomial.C v) := by
      simp [σPjRingHom, reindexQuotRingHom, reindexAmbPoly0]
    rw [hfix]
    exact hc.symm
  · rcases v with ℓ | ν
    · have hℓ := hagree_Pbar (qBarjRingHom L a b D hs j (MvPolynomial.X ℓ))
      simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        σUjRingHom, IsLocalization.Away.lift_eq]
      have hfix : σPjRingHom L a b D hs j g (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ))) =
          Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ)) := by
        simp [σPjRingHom, reindexQuotRingHom, reindexAmbPoly0]
      rw [hfix]
      simpa [qBarjRingHom, baseToQuot] using hℓ.symm
    · simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        σUjRingHom, IsLocalization.Away.lift_eq]
      change r₂ ν = φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
        (σPjRingHom L a b D hs j g (xPj L a b D hs j ν)))
      rw [σPjRingHom_xPj]
      exact hgFun ν





section FiberBijection




def IsBadRoot {Ω : Type u} [Field Ω] (φY : CoordX0 k L →+* Ω) (r : Ω) : Prop :=
  (∃ i : Fin s,
    ((FpolyBase (k := k) L a b i).map φY).eval r = 0 ∧
    ((GpolyBase (k := k) L a b i).map φY).eval r = 0) ∨
  ((D.map (φY.comp MvPolynomial.C)).eval r = 0 ∧
    ((FpolyBase (k := k) L a b ⟨0, hs⟩).map φY).eval r = 0)




def badRootsFinset {Ω : Type u} [Field Ω] [DecidableEq Ω] (φY : CoordX0 k L →+* Ω) : Finset Ω :=
  by
    classical
    exact ((annihilatingMonicPoly (k := k) L a b D).map φY).roots.toFinset.filter
      (IsBadRoot (k := k) L a b D hs φY)


lemma mem_badRootsFinset {Ω : Type u} [Field Ω] [DecidableEq Ω] (φY : CoordX0 k L →+* Ω)
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0) (r : Ω) :
    r ∈ badRootsFinset (k := k) L a b D hs φY ↔ IsBadRoot (k := k) L a b D hs φY r := by
  classical
  have hmon : ((annihilatingMonicPoly (k := k) L a b D).map φY).Monic :=
    (annihilatingMonicPoly_monic L a b D hb hdeg hD).map φY
  simp only [badRootsFinset, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero,
    Polynomial.IsRoot.def, and_iff_right_iff_imp]
  intro hbad
  rw [annihilatingMonicPoly, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.eval_mul, Polynomial.eval_prod]
  rcases hbad with ⟨i, hi, _⟩ | ⟨hDr, _⟩
  · rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    rw [Polynomial.map_mul, Polynomial.eval_mul, hi, mul_zero]
  · rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_map, hDr, mul_zero, mul_zero]




lemma markIdeal0Poly_le_ker_iff {Ω : Type u} [Field Ω] (j : ℕ) (ν : Fin j)
    (φ : AmbPoly0 k L j →+* Ω) :
    markIdeal0Poly (k := k) L a b D hs j ν ≤ RingHom.ker φ ↔
      IsBadRoot (k := k) L a b D hs (φ.comp (MvPolynomial.rename Sum.inl).toRingHom)
        (φ (MvPolynomial.X (Sum.inr ν))) := by
  let φY : CoordX0 k L →+* Ω := φ.comp (MvPolynomial.rename Sum.inl).toRingHom
  have hF : ∀ i : Fin s,
      (Fpoly0Poly (k := k) (L := L) (j := j) a b i).map φ =
        (FpolyBase (k := k) L a b i).map φY := by
    intro i
    rw [← map_FpolyBase_inl L a b j i, Polynomial.map_map]
  have hG : ∀ i : Fin s, (Gpoly0Poly (L := L) (j := j) a b i).map φ =
        (GpolyBase L a b i).map φY := by
    intro i
    have hC : φ.comp (MvPolynomial.C : k →+* AmbPoly0 k L j) =
        φY.comp (MvPolynomial.C : k →+* CoordX0 k L) := by ext c; simp [φY]
    unfold Gpoly0Poly GpolyBase
    rw [Polynomial.map_add, ← Polynomial.derivative_map, hF i, Polynomial.map_mul,
      Polynomial.map_map, hC, Polynomial.map_add, ← Polynomial.derivative_map,
      Polynomial.map_mul, Polynomial.map_map]
    simp [φY, Vpoly, Polynomial.map_sum, Polynomial.map_monomial]
  have hDmap : (D.map (MvPolynomial.C : k →+* AmbPoly0 k L j)).map φ =
      D.map (φY.comp MvPolynomial.C) := by
    rw [Polynomial.map_map]; congr 1; ext c; simp [φY]
  have hspan_iff : ∀ (u v : AmbPoly0 k L j),
      Ideal.span (Set.insert u {v}) ≤ RingHom.ker φ ↔ φ u = 0 ∧ φ v = 0 := by
    intro u v
    rw [Ideal.span_le]
    constructor
    · intro h
      exact ⟨h (Set.mem_insert u {v}), h (Set.mem_insert_of_mem u rfl)⟩
    · rintro ⟨hu, hv⟩ x (rfl | rfl)
      · exact hu
      · exact hv
  have hker_prime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  rw [markIdeal0Poly, hker_prime.inf_le]
  have hiInf : (⨅ i : Fin s,
      Ideal.span (Set.insert
        ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
        {(Gpoly0Poly (k := k) (L := L) (j := j) a b i).eval
          (MvPolynomial.X (Sum.inr ν))})) ≤ RingHom.ker φ ↔
      ∃ i : Fin s,
        Ideal.span (Set.insert
          ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
          {(Gpoly0Poly (k := k) (L := L) (j := j) a b i).eval
            (MvPolynomial.X (Sum.inr ν))}) ≤ RingHom.ker φ := by
    constructor
    · intro h
      by_contra hall
      push Not at hall
      have hpick : ∀ i : Fin s, ∃ g ∈ Ideal.span (Set.insert
          ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
          {(Gpoly0Poly (k := k) (L := L) (j := j) a b i).eval
            (MvPolynomial.X (Sum.inr ν))}), φ g ≠ 0 := by
        intro i
        have hi := hall i
        rw [IsConcreteLE.not_le_iff_exists] at hi
        obtain ⟨g, hg, hgn⟩ := hi
        exact ⟨g, hg, hgn⟩
      choose g hg hgn using hpick
      have hprod_mem : (∏ i : Fin s, g i) ∈ ⨅ i : Fin s,
          Ideal.span (Set.insert
            ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
            {(Gpoly0Poly (k := k) (L := L) (j := j) a b i).eval
              (MvPolynomial.X (Sum.inr ν))}) := by
        rw [Ideal.mem_iInf]
        intro i
        rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
        exact Ideal.mul_mem_right _ _ (hg i)
      have h0 : φ (∏ i : Fin s, g i) = 0 := h hprod_mem
      rw [map_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, _, hi0⟩ := h0
      exact hgn i hi0
    · rintro ⟨i, hi⟩
      exact (iInf_le _ i).trans hi
  rw [hiInf]
  refine or_congr ?_ ?_
  · refine exists_congr fun i ↦ ?_
    rw [hspan_iff]
    have he1 : φ ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν))) =
        ((FpolyBase (k := k) L a b i).map φY).eval (φ (MvPolynomial.X (Sum.inr ν))) := by
      rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, hF i]
    have he2 : φ ((Gpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν))) =
        ((GpolyBase (k := k) L a b i).map φY).eval (φ (MvPolynomial.X (Sum.inr ν))) := by
      rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map,
        hG i]
    rw [he1, he2]
  · rw [hspan_iff]
    have he1 : φ ((D.map (MvPolynomial.C : k →+* AmbPoly0 k L j)).eval (MvPolynomial.X (Sum.inr ν))) =
        (D.map (φY.comp MvPolynomial.C)).eval (φ (MvPolynomial.X (Sum.inr ν))) := by
      rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, hDmap]
    have he2 : φ ((Fpoly0Poly (k := k) (L := L) (j := j) a b ⟨0, hs⟩).eval (MvPolynomial.X (Sum.inr ν))) =
        ((FpolyBase (k := k) L a b ⟨0, hs⟩).map φY).eval (φ (MvPolynomial.X (Sum.inr ν))) := by
      rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, hF ⟨0, hs⟩]
    rw [he1, he2]




def ringHomOfDistinctBadRoots {Ω : Type u} [Field Ω] (j : ℕ)
    (φY : CoordX0 k L →+* Ω) (r : Fin j → Ω)
    (hbad : ∀ ν : Fin j, IsBadRoot (k := k) L a b D hs φY (r ν))
    (hinj : Function.Injective r) :
    R_Uj (k := k) L a b D hs j →+* Ω :=
  let φAmb : AmbPoly0 k L j →+* Ω :=
    MvPolynomial.eval₂Hom (φY.comp MvPolynomial.C)
      (Sum.elim (fun ℓ ↦ φY (MvPolynomial.X ℓ)) r)
  have hcomp : φAmb.comp (MvPolynomial.rename Sum.inl).toRingHom = φY := by
    ext v
    · simp [φAmb]
    · simp [φAmb]
  have hker : incidencePolyIdeal0 (k := k) L a b D hs j ≤ RingHom.ker φAmb := by
    rw [incidencePolyIdeal0, iSup_le_iff]
    intro ν
    rw [markIdeal0Poly_le_ker_iff, hcomp]
    simpa [φAmb] using hbad ν
  let φP : R_Pj (k := k) L a b D hs j →+* Ω := Ideal.Quotient.lift (incidencePolyIdeal0 (k := k) L a b D hs j) φAmb (fun x hx ↦ RingHom.mem_ker.mp (hker hx))
  have hud : IsUnit (φP (dPj L a b D hs j)) := by
    rw [isUnit_iff_ne_zero, dPj, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    rw [Finset.mem_offDiag] at hp
    rw [map_sub]
    have hval : ∀ ν : Fin j, φP (xPj L a b D hs j ν) = r ν := fun ν ↦ by
      dsimp only [φP, xPj]
      rw [Ideal.Quotient.lift_mk]
      simp [φAmb]
    rw [hval, hval]
    exact sub_ne_zero.mpr (fun h ↦ hp.2.2 (hinj h))
  IsLocalization.Away.lift (dPj L a b D hs j) hud


lemma ringHomOfDistinctBadRoots_xPj {Ω : Type u} [Field Ω] (j : ℕ)
    (φY : CoordX0 k L →+* Ω) (r : Fin j → Ω)
    (hbad : ∀ ν : Fin j, IsBadRoot (k := k) L a b D hs φY (r ν))
    (hinj : Function.Injective r) (ν : Fin j) :
    ringHomOfDistinctBadRoots L a b D hs j φY r hbad hinj
      (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν)) = r ν := by
  dsimp only [ringHomOfDistinctBadRoots, xPj]
  rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
  simp


lemma ringHomOfDistinctBadRoots_base {Ω : Type u} [Field Ω] (j : ℕ)
    (φY : CoordX0 k L →+* Ω) (r : Fin j → Ω)
    (hbad : ∀ ν : Fin j, IsBadRoot (k := k) L a b D hs φY (r ν))
    (hinj : Function.Injective r) :
    ((ringHomOfDistinctBadRoots L a b D hs j φY r hbad hinj).comp
      (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp
      (baseToQuot L a b D hs j) = φY := by
  ext v
  · dsimp only [RingHom.comp_apply, baseToQuot, ringHomOfDistinctBadRoots]
    rw [IsLocalization.Away.lift_eq]
    erw [Ideal.Quotient.lift_mk]; simp
  · dsimp only [RingHom.comp_apply, baseToQuot, ringHomOfDistinctBadRoots]
    rw [IsLocalization.Away.lift_eq]
    erw [Ideal.Quotient.lift_mk]; simp


lemma eq_ϖ_of_same_badRoot_image {Ω : Type u} [Field Ω] [DecidableEq Ω]
    (j : ℕ) (ybar : Spec (.of Ω) ⟶ Y_gwx (k := k) L)
    (u₁ u₂ : Spec (.of Ω) ⟶ U_gwx_j L a b D hs j)
    (hy₁ : u₁ ≫ jU_gwx_j L a b D hs j ≫ q_gwx_j L a b D hs j = ybar)
    (hy₂ : u₂ ≫ jU_gwx_j L a b D hs j ≫ q_gwx_j L a b D hs j = ybar)
    (himg : Finset.univ.image (fun ν : Fin j ↦
      (Scheme.Spec.preimage u₁).unop.hom
        (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν))) =
      Finset.univ.image (fun ν : Fin j ↦
        (Scheme.Spec.preimage u₂).unop.hom
          (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν)))) :
    u₁ ≫ ϖ_gwx_j L a b D hs j = u₂ ≫ ϖ_gwx_j L a b D hs j := by
  let φY : CoordX0 k L →+* Ω := (Scheme.Spec.preimage ybar).unop.hom
  have hybar : Spec.map (CommRingCat.ofHom φY) = ybar := Scheme.Spec.map_preimage ybar
  let φ₁ := (Scheme.Spec.preimage u₁).unop.hom
  let φ₂ := (Scheme.Spec.preimage u₂).unop.hom
  have hu₁ : Spec.map (CommRingCat.ofHom φ₁) = u₁ := Scheme.Spec.map_preimage u₁
  have hu₂ : Spec.map (CommRingCat.ofHom φ₂) = u₂ := Scheme.Spec.map_preimage u₂
  let r₁ : Fin j → Ω := fun ν ↦ φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν))
  let r₂ : Fin j → Ω := fun ν ↦ φ₂ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν))
  have hr₂_inj : Function.Injective r₂ := by
    intro ν₁ ν₂ h; by_contra hne
    have h0 : φ₂ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) = 0 := by
      change φ₂ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
        (∏ p ∈ (Finset.univ : Finset (Fin j)).offDiag, (xPj L a b D hs j p.1 - xPj L a b D hs j p.2))) = 0
      rw [map_prod, map_prod]
      refine Finset.prod_eq_zero (i := (ν₁, ν₂)) (by simp [Finset.mem_offDiag, hne]) ?_
      rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
    exact ((IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j)).map φ₂).ne_zero h0
  have hsub : ∀ ν : Fin j, ∃ μ : Fin j, r₂ ν = r₁ μ := by
    intro ν
    have hmem : r₂ ν ∈ Finset.univ.image r₁ := by
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ ν)
    rw [Finset.mem_image] at hmem
    obtain ⟨μ, _, hμ⟩ := hmem
    exact ⟨μ, hμ.symm⟩
  choose gFun hgFun using hsub
  have hg_inj : Function.Injective gFun := fun ν₁ ν₂ h ↦ hr₂_inj (by rw [hgFun ν₁, hgFun ν₂, h])
  let g : Equiv.Perm (Fin j) := Equiv.ofBijective gFun (Finite.injective_iff_bijective.mp hg_inj)
  have hbase₁ : (φ₁.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp
      (baseToQuot L a b D hs j) = φY := by
    have hspec : Spec.map (CommRingCat.ofHom ((φ₁.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp
        (baseToQuot L a b D hs j))) = Spec.map (CommRingCat.ofHom φY) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, hu₁, hybar]
      exact hy₁
    exact congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.map_injective hspec)
  have hbase₂ : (φ₂.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp
      (baseToQuot L a b D hs j) = φY := by
    have hspec : Spec.map (CommRingCat.ofHom ((φ₂.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp
        (baseToQuot L a b D hs j))) = Spec.map (CommRingCat.ofHom φY) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, hu₂, hybar]
      exact hy₂
    exact congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.map_injective hspec)
  have hu₂_eq : u₂ = u₁ ≫ σU_gwx_j L a b D hs j g := by
    rw [← hu₁, ← hu₂, σU_gwx_j, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (dPj L a b D hs j))
    apply Ideal.Quotient.ringHom_ext
    ext v
    · have h1 := RingHom.congr_fun hbase₁ (MvPolynomial.C v)
      have h2 := RingHom.congr_fun hbase₂ (MvPolynomial.C v)
      simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        σUjRingHom, IsLocalization.Away.lift_eq]
      have hfix : σPjRingHom L a b D hs j g (Ideal.Quotient.mk _ (MvPolynomial.C v)) =
          Ideal.Quotient.mk _ (MvPolynomial.C v) := by
        simp [σPjRingHom, reindexQuotRingHom, reindexAmbPoly0]
      rw [hfix]
      simpa [baseToQuot] using h2.trans h1.symm
    · rcases v with ℓ | ν
      · have h1 := RingHom.congr_fun hbase₁ (MvPolynomial.X ℓ)
        have h2 := RingHom.congr_fun hbase₂ (MvPolynomial.X ℓ)
        simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
          σUjRingHom, IsLocalization.Away.lift_eq]
        have hfix : σPjRingHom L a b D hs j g (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ))) =
            Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ)) := by
          simp [σPjRingHom, reindexQuotRingHom, reindexAmbPoly0]
        rw [hfix]
        simpa [baseToQuot] using h2.trans h1.symm
      · simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
          σUjRingHom, IsLocalization.Away.lift_eq]
        change r₂ ν = φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
          (σPjRingHom L a b D hs j g (xPj L a b D hs j ν)))
        rw [σPjRingHom_xPj]
        exact hgFun ν
  rw [hu₂_eq, Category.assoc, σU_comp_ϖ_j]







def realGWX_I_geometricFiber_equiv_subsets {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (j : ℕ)
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (ybar : Spec (.of Ω) ⟶ Y_gwx (k := k) (L := L)) :
    Scheme.Hom.GeometricFiber (jI_gwx_j L a b D hs j ≫ qbar_gwx_j L a b D hs j) ybar ≃
      { T : Finset Ω // T ⊆ badRootsFinset (k := k) L a b D hs ((Scheme.Spec.preimage ybar).unop.hom) ∧
        T.card = j } := by
  classical
  let φY : CoordX0 k L →+* Ω := (Scheme.Spec.preimage ybar).unop.hom
  have hybar : Spec.map (CommRingCat.ofHom φY) = ybar := Scheme.Spec.map_preimage ybar
  let S : Finset Ω := badRootsFinset (k := k) L a b D hs φY
  have hlift : ∀ z : Scheme.Hom.GeometricFiber (jI_gwx_j L a b D hs j ≫ qbar_gwx_j L a b D hs j) ybar,
      ∃ u : Spec (.of Ω) ⟶ U_gwx_j L a b D hs j, u ≫ ϖ_gwx_j L a b D hs j = z.1 :=
    fun z ↦ exists_lift_ϖ_gwx_j L a b D hs j z.1

  let toFun : Scheme.Hom.GeometricFiber (jI_gwx_j L a b D hs j ≫ qbar_gwx_j L a b D hs j) ybar →
      { T : Finset Ω // T ⊆ S ∧ T.card = j } := fun z ↦
    let u := (hlift z).choose
    let hu := (hlift z).choose_spec
    let φU : R_Uj L a b D hs j →+* Ω := (Scheme.Spec.preimage u).unop.hom
    have hu_spec : Spec.map (CommRingCat.ofHom φU) = u := Scheme.Spec.map_preimage u
    let r : Fin j → Ω := fun ν ↦ φU (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν))
    have hbase_eq : (φU.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp
        (baseToQuot L a b D hs j) = φY := by
      have hspec : Spec.map (CommRingCat.ofHom ((φU.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp
          (baseToQuot L a b D hs j))) = Spec.map (CommRingCat.ofHom φY) := by
        rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, hu_spec, hybar]
        change u ≫ jU_gwx_j L a b D hs j ≫ q_gwx_j L a b D hs j = ybar
        rw [← ϖbar_comp_qbar_j, ← Category.assoc (jU_gwx_j L a b D hs j),
          (isPullback_gwx_j L a b D hs j).w, Category.assoc, ← Category.assoc u, hu, z.2]
      exact congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.map_injective hspec)
    have hr_inj : Function.Injective r := by
      intro ν₁ ν₂ h
      by_contra hne
      have h0 : φU (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (dPj L a b D hs j)) = 0 := by
        change φU (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j)
          (∏ p ∈ (Finset.univ : Finset (Fin j)).offDiag, (xPj L a b D hs j p.1 - xPj L a b D hs j p.2))) = 0
        rw [map_prod, map_prod]
        refine Finset.prod_eq_zero (i := (ν₁, ν₂)) (by simp [Finset.mem_offDiag, hne]) ?_
        rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
      exact ((IsLocalization.Away.algebraMap_isUnit (dPj L a b D hs j)).map φU).ne_zero h0
    have hr_sub : Finset.univ.image r ⊆ S := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨ν, _, rfl⟩ := hw
      rw [mem_badRootsFinset L a b D hs φY hb hdeg hD]
      let φAmb : AmbPoly0 k L j →+* Ω :=
        (φU.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp (Ideal.Quotient.mk _)
      have hle : markIdeal0Poly L a b D hs j ν ≤ RingHom.ker φAmb := by
        intro g hg
        change φU (algebraMap _ _ (Ideal.Quotient.mk _ g)) = 0
        have hmem : g ∈ incidencePolyIdeal0 L a b D hs j := le_iSup (markIdeal0Poly L a b D hs j) ν hg
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, map_zero]
      rw [markIdeal0Poly_le_ker_iff] at hle
      have hcompY : φAmb.comp (MvPolynomial.rename Sum.inl).toRingHom = φY := hbase_eq
      rw [hcompY] at hle
      exact hle
    ⟨Finset.univ.image r, hr_sub, by rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]⟩


  let invFun : { T : Finset Ω // T ⊆ S ∧ T.card = j } →
      Scheme.Hom.GeometricFiber (jI_gwx_j L a b D hs j ≫ qbar_gwx_j L a b D hs j) ybar := fun T ↦
    let e : Fin j ≃ T.1 := (Fintype.equivFinOfCardEq (by simp [T.2.2])).symm
    let r : Fin j → Ω := fun ν ↦ (e ν).1
    have hr_bad : ∀ ν, IsBadRoot (k := k) L a b D hs φY (r ν) := fun ν ↦
      (mem_badRootsFinset L a b D hs φY hb hdeg hD _).mp (T.2.1 (e ν).2)
    have hr_inj : Function.Injective r := Subtype.val_injective.comp e.injective
    let φU : R_Uj L a b D hs j →+* Ω := ringHomOfDistinctBadRoots L a b D hs j φY r hr_bad hr_inj
    let uPt : Spec (.of Ω) ⟶ U_gwx_j L a b D hs j := Spec.map (CommRingCat.ofHom φU)
    ⟨uPt ≫ ϖ_gwx_j L a b D hs j, by
      rw [Category.assoc, ← Category.assoc (ϖ_gwx_j L a b D hs j), ← (isPullback_gwx_j L a b D hs j).w,
        Category.assoc, ϖbar_comp_qbar_j]
      dsimp only [uPt]; rw [← hybar, jU_gwx_j, q_gwx_j, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext
      exact ringHomOfDistinctBadRoots_base L a b D hs j φY r hr_bad hr_inj⟩

  refine ⟨toFun, invFun, ?_, ?_⟩
  ·                          
    intro z
    apply Subtype.ext
    let u₁ := (hlift z).choose
    have hu₁ : u₁ ≫ ϖ_gwx_j L a b D hs j = z.1 := (hlift z).choose_spec
    let T := toFun z
    let e : Fin j ≃ T.1 := (Fintype.equivFinOfCardEq (by simp [T.2.2])).symm
    let r₂ : Fin j → Ω := fun ν ↦ (e ν).1
    have hr₂_bad : ∀ ν, IsBadRoot (k := k) L a b D hs φY (r₂ ν) := fun ν ↦
      (mem_badRootsFinset L a b D hs φY hb hdeg hD (r₂ ν)).mp (T.2.1 (e ν).2)
    have hr₂_inj : Function.Injective r₂ := fun ν₁ ν₂ h ↦ e.injective (Subtype.ext h)
    let φU₂ : R_Uj L a b D hs j →+* Ω := ringHomOfDistinctBadRoots L a b D hs j φY r₂ hr₂_bad hr₂_inj
    let u₂ : Spec (.of Ω) ⟶ U_gwx_j L a b D hs j := Spec.map (CommRingCat.ofHom φU₂)
    change u₂ ≫ ϖ_gwx_j L a b D hs j = z.1
    rw [← hu₁]
    symm
    refine eq_ϖ_of_same_badRoot_image L a b D hs j ybar u₁ u₂ ?_ ?_ ?_
    · rw [← ϖbar_comp_qbar_j, ← Category.assoc (jU_gwx_j L a b D hs j),
        (isPullback_gwx_j L a b D hs j).w, Category.assoc, ← Category.assoc u₁, hu₁, z.2]
    · rw [← hybar, jU_gwx_j, q_gwx_j, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext
      exact ringHomOfDistinctBadRoots_base L a b D hs j φY r₂ hr₂_bad hr₂_inj
    ·                                                 
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hpre : ∀ (f : R_Uj L a b D hs j →+* Ω),
          (Scheme.Spec.preimage (Spec.map (CommRingCat.ofHom f))).unop.hom = f := fun f ↦
        congrArg (fun g ↦ g.unop.hom) (Scheme.Spec.preimage_map (CommRingCat.ofHom f).op)
      rw [hpre]
      constructor
      · rintro ⟨ν, rfl⟩
        have hmem : (Scheme.Spec.preimage u₁).unop.hom
            (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν)) ∈
            T.1 := Finset.mem_image_of_mem _ (Finset.mem_univ ν)
        refine ⟨e.symm ⟨_, hmem⟩, ?_⟩
        dsimp only [φU₂]
        rw [ringHomOfDistinctBadRoots_xPj]
        simp [r₂, e]
      · rintro ⟨ν, rfl⟩
        have hval : φU₂
            (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν)) ∈
            T.1 := by
          dsimp only [φU₂]
          rw [ringHomOfDistinctBadRoots_xPj]
          exact (e ν).2
        simpa [T, toFun, u₁] using hval
  ·                          
    intro T
    apply Subtype.ext
    dsimp only [toFun, invFun]
    let e : Fin j ≃ T.1 := (Fintype.equivFinOfCardEq (by simp [T.2.2])).symm
    let rT : Fin j → Ω := fun ν ↦ (e ν).1
    have hrT_bad : ∀ ν, IsBadRoot (k := k) L a b D hs φY (rT ν) := fun ν ↦
      (mem_badRootsFinset L a b D hs φY hb hdeg hD _).mp (T.2.1 (e ν).2)
    have hrT_inj : Function.Injective rT := Subtype.val_injective.comp e.injective
    let φT : R_Uj L a b D hs j →+* Ω := ringHomOfDistinctBadRoots L a b D hs j φY rT hrT_bad hrT_inj
    let uT : Spec (.of Ω) ⟶ U_gwx_j L a b D hs j := Spec.map (CommRingCat.ofHom φT)
    let u₁ := (hlift (invFun T)).choose
    have hu₁ : u₁ ≫ ϖ_gwx_j L a b D hs j = uT ≫ ϖ_gwx_j L a b D hs j := (hlift (invFun T)).choose_spec

    let φ₁ := (Scheme.Spec.preimage u₁).unop.hom
    have hpre₁ : Spec.map (CommRingCat.ofHom φ₁) = u₁ := Scheme.Spec.map_preimage u₁
    have hagree_I : φ₁.comp (ϖjRingHom L a b D hs j) = φT.comp (ϖjRingHom L a b D hs j) := by
      have hspec : Spec.map (CommRingCat.ofHom (φ₁.comp (ϖjRingHom L a b D hs j))) =
          Spec.map (CommRingCat.ofHom (φT.comp (ϖjRingHom L a b D hs j))) := by
        rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, hpre₁]
        exact hu₁
      exact congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.map_injective hspec)
    have hagree_Pbar : ∀ r : R_Pbarj L a b D hs j,
        φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r.1) =
          φT (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) r.1) := by
      intro r
      have h := RingHom.congr_fun hagree_I (algebraMap (R_Pbarj L a b D hs j) (R_Ij L a b D hs j) r)
      simpa [RingHom.comp_apply, ϖjRingHom, IsLocalization.Away.lift_eq, ϖBarjRingHom] using h
    let r₁ : Fin j → Ω := fun ν ↦ φ₁ (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j) (xPj L a b D hs j ν))
    have hpoly : (∏ ν : Fin j, (Polynomial.X - Polynomial.C (r₁ ν))) =
        ∏ ν : Fin j, (Polynomial.X - Polynomial.C (rT ν)) := by
      have h1 : (symPolyPbarj L a b D hs j).map
          ((φ₁.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp (ϖBarjRingHom L a b D hs j)) =
          ∏ ν : Fin j, (Polynomial.X - Polynomial.C (r₁ ν)) := by
        rw [← Polynomial.map_map, map_symPolyPbarj, symPolyPj, Polynomial.map_prod]
        refine Finset.prod_congr rfl fun ν _ ↦ by simp [r₁]
      have h2 : (symPolyPbarj L a b D hs j).map
          ((φT.comp (algebraMap (R_Pj L a b D hs j) (R_Uj L a b D hs j))).comp (ϖBarjRingHom L a b D hs j)) =
          ∏ ν : Fin j, (Polynomial.X - Polynomial.C (rT ν)) := by
        rw [← Polynomial.map_map, map_symPolyPbarj, symPolyPj, Polynomial.map_prod]
        refine Finset.prod_congr rfl fun ν _ ↦ by
          simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.comp_apply]
          rw [ringHomOfDistinctBadRoots_xPj]
      rw [← h1, ← h2]
      congr 1; ext r; exact hagree_Pbar r
    ext w
    change w ∈ Finset.univ.image r₁ ↔ w ∈ T.1
    rw [Finset.mem_image]
    constructor
    · rintro ⟨ν, _, rfl⟩
      have h0 : (∏ μ : Fin j, (Polynomial.X - Polynomial.C (rT μ))).eval (r₁ ν) = 0 := by
        rw [← hpoly, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨μ, _, hμ⟩ := h0
      have hval : r₁ ν = rT μ := sub_eq_zero.mp (by simpa using hμ)
      rw [hval]
      exact (e μ).2
    · intro hw
      have h0 : (∏ ν : Fin j, (Polynomial.X - Polynomial.C (r₁ ν))).eval w = 0 := by
        rw [hpoly, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (i := e.symm ⟨w, hw⟩) (Finset.mem_univ _) ?_
        simp [rT]
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨ν, _, hν⟩ := h0
      exact ⟨ν, Finset.mem_univ ν, (sub_eq_zero.mp (by simpa using hν)).symm⟩




lemma isEmpty_I_geometricFiber_of_empty_badRoots {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {j : ℕ} (hj : 1 ≤ j)
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (ybar : Spec (.of Ω) ⟶ Y_gwx (k := k) (L := L))
    (hempty : badRootsFinset (k := k) L a b D hs ((Scheme.Spec.preimage ybar).unop.hom) = ∅) :
    IsEmpty (Scheme.Hom.GeometricFiber (jI_gwx_j L a b D hs j ≫ qbar_gwx_j L a b D hs j) ybar) := by
  refine ⟨fun z ↦ ?_⟩
  let T := realGWX_I_geometricFiber_equiv_subsets L a b D hs j hb hdeg hD ybar z
  have hsub : T.1 ⊆ ∅ := hempty ▸ T.2.1
  have hcard : T.1.card = 0 := by rw [Finset.subset_empty.mp hsub]; rfl
  have := T.2.2
  omega




def realGWX_I1_geometricFiber_equiv_badRoots {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (ybar : Spec (.of Ω) ⟶ Y_gwx (k := k) (L := L)) :
    Scheme.Hom.GeometricFiber (jI_gwx_j L a b D hs 1 ≫ qbar_gwx_j L a b D hs 1) ybar ≃
      { r : Ω // r ∈ badRootsFinset (k := k) L a b D hs ((Scheme.Spec.preimage ybar).unop.hom) } :=
  (realGWX_I_geometricFiber_equiv_subsets L a b D hs 1 hb hdeg hD ybar).trans
    { toFun := fun T ↦
        let h1 := Finset.card_eq_one.mp T.2.2
        let x := h1.choose
        ⟨x, T.2.1 (by have hx : T.1 = {x} := h1.choose_spec; rw [hx]; exact Finset.mem_singleton_self x)⟩
      invFun := fun r ↦ ⟨{r.1}, Finset.singleton_subset_iff.mpr r.2, Finset.card_singleton r.1⟩
      left_inv := fun T ↦ by
        apply Subtype.ext
        exact (Finset.card_eq_one.mp T.2.2).choose_spec.symm
      right_inv := fun r ↦ by
        apply Subtype.ext
        have hspec := (Finset.card_eq_one.mp (Finset.card_singleton r.1)).choose_spec
        exact Finset.singleton_injective hspec.symm }




def realGWX_I2_geometricFiber_equiv_pairs {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L.1 ≤ (b i).natDegree)
    (hD : D ≠ 0)
    (ybar : Spec (.of Ω) ⟶ Y_gwx (k := k) (L := L)) :
    Scheme.Hom.GeometricFiber (jI_gwx_j L a b D hs 2 ≫ qbar_gwx_j L a b D hs 2) ybar ≃
      { T : Finset Ω // T ⊆ badRootsFinset (k := k) L a b D hs ((Scheme.Spec.preimage ybar).unop.hom) ∧
        T.card = 2 } :=
  realGWX_I_geometricFiber_equiv_subsets L a b D hs 2 hb hdeg hD ybar


end FiberBijection


end GeneralJ


end


end AstraIncJ
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncZero
section
open Polynomial
namespace AstraIncZero
noncomputable section
universe u
variable {k Ω : Type u} [Field k] [Field Ω] (l r : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (f : GouGWXOnePointRealD1.CoordX0 k l →+* Ω)

def slice (r : ℕ) (f : GouGWXOnePointRealD1.CoordX0 k l →+* Ω) :
    AstraIncD1.CoordX0 k (l,r) →+* Ω :=
  MvPolynomial.eval₂Hom (f.comp MvPolynomial.C)
    (Sum.elim (fun i => f (MvPolynomial.X i)) (fun _ => 0))

lemma sliceC : (slice l r f).comp MvPolynomial.C = f.comp MvPolynomial.C := by
  ext c; simp [slice]

lemma sliceF (i : Fin s) :
    (AstraIncJ.FpolyBase (l,r) a b i).map (slice l r f) =
    (GouGWXOnePointRealJ.FpolyBase l a b i).map f := by
  unfold AstraIncJ.FpolyBase GouGWXOnePointRealJ.FpolyBase
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map]
  simp [AstraIncJ.WpolyBase, GouGWXOnePointRealJ.WpolyBase, slice,
    Polynomial.map_sum, Polynomial.map_monomial]

lemma sliceG (i : Fin s) :
    (AstraIncJ.GpolyBase (l,r) a b i).map (slice l r f) =
    ((GouGWXOnePointRealJ.FpolyBase l a b i).map f).derivative := by
  unfold AstraIncJ.GpolyBase
  rw [Polynomial.map_add, ← Polynomial.derivative_map, sliceF, Polynomial.map_mul]
  simp [slice, Polynomial.map_sum, Polynomial.map_monomial]

theorem slice_bad : AstraIncJ.IsBadRoot (l,r) a b D hs (slice l r f) =
    GouGWXOnePointRealJ.IsBadRoot l a b D hs f := by
  funext x
  simp only [AstraIncJ.IsBadRoot, GouGWXOnePointRealJ.IsBadRoot, sliceF, sliceG]
  erw [sliceC l r f]

theorem slice_finset [DecidableEq Ω] (hb : ∀ i, b i ≠ 0)
    (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + l ≤ (b i).natDegree) (hD : D ≠ 0) :
    AstraIncJ.badRootsFinset (l,r) a b D hs (slice l r f) =
      GouGWXOnePointRealJ.badRootsFinset l a b D hs f := by
  ext x
  rw [AstraIncJ.mem_badRootsFinset _ _ _ _ _ _ hb hdeg hD,
    GouGWXOnePointRealJ.mem_badRootsFinset _ _ _ _ _ _ hb hdeg hD, slice_bad]

end
end AstraIncZero

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletFiber
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AstraK2
namespace AstraPellet
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {Y : Scheme} (d : R) (j : Y ⟶ sp R)
   (g : Y ⟶ sp k)
set_option maxHeartbeats 1200000 in
abbrev RP {T : Scheme} (f : T ⟶ sp k) := {u : sp k ⟶ T // u ≫ f = 𝟙 _}
set_option maxHeartbeats 1200000 in
def fibCoord (y : sp k ⟶ Y) (u : fiber d j y) :
    {z : k // z^2 = ev (y ≫ j) d} :=
  ⟨coord d j y u (x d), valSq d _ _ (coord_over d j y u)⟩
set_option maxHeartbeats 1200000 in
def fibEquiv (y : sp k ⟶ Y) :
    fiber d j y ≃ {z : k // z^2 = ev (y ≫ j) d} := by
  refine Equiv.ofBijective (fibCoord d j y) ⟨?_,?_⟩
  · intro u v h
    have e : coord d j y u = coord d j y v :=
      AdjoinRoot.ringHom_ext ((coord_over d j y u).trans (coord_over d j y v).symm)
        (congrArg Subtype.val h)
    apply Subtype.ext
    apply pullback.hom_ext
    · exact u.2.trans v.2.symm
    · exact (sm_ev _).symm.trans ((congrArg sm e).trans (sm_ev _))
  · rintro ⟨t,ht⟩
    have hv : (pol d).eval₂ (ev (y ≫ j)) t = 0 := by simp [pol,ht]
    let f := AdjoinRoot.lift _ t hv
    have he : f.comp (ι d) = ev (y ≫ j) := AdjoinRoot.lift_comp_of _
    have c : y ≫ j = sm f ≫ sm (ι d) := by rw [← sm_comp,he,sm_ev]
    let u : fiber d j y := ⟨pullback.lift y (sm f) c,pullback.lift_fst _ _ _⟩
    have ef : coord d j y u = f := by
      apply inj
      rw [coord, sm_ev]
      exact pullback.lift_snd _ _ _
    refine ⟨u,Subtype.ext ?_⟩
    change coord d j y u (x d) = t
    rw [ef]
    exact AdjoinRoot.lift_root _
set_option maxHeartbeats 1200000 in
def rpEquiv : RP (π d j ≫ g) ≃ Σ y : RP g, fiber d j y.val where
  toFun u := ⟨⟨u.val ≫ π d j,by rw [Category.assoc]; exact u.property⟩,u.val,rfl⟩
  invFun v := ⟨v.2.val,by rw [← Category.assoc,v.2.property]; exact v.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y,hg⟩,⟨x,e⟩⟩
    change x ≫ π d j = y at e
    subst y
    rfl
set_option maxHeartbeats 1200000 in
def coverEquiv : RP (π d j ≫ g) ≃ Σ y : RP g, {t : k // t^2 = ev (y.val ≫ j) d} :=
  (rpEquiv d j g).trans (Equiv.sigmaCongrRight fun y => fibEquiv d j y.val)
set_option maxHeartbeats 1200000 in
theorem coverCard :
    Nat.card (RP (π d j ≫ g)) = Nat.card (Σ y : RP g, {t : k // t^2 = ev (y.val ≫ j) d}) :=
  Nat.card_congr (coverEquiv d j g)

end
end AstraPellet

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletGeom
section
section
open CategoryTheory AlgebraicGeometry AstraK2 FiniteField
namespace AstraPellet
noncomputable section

variable {k R : Type} [Field k] [Fintype k] [CommRing R] {Y : Scheme} (d : R) (j : Y ⟶ sp R)
   (y : sp k ⟶ Y)




set_option maxHeartbeats 1250000 in
abbrev points := fiber d j (sm (algebraMap k (AlgebraicClosure k)) ≫ y)


set_option maxHeartbeats 1250000 in
def geo (v : points d j y) : points d j y :=
  ⟨((specGeometricFrobenius k).asIso.hom) ≫ v.val, by
    rw [Category.assoc, v.property, ← Category.assoc]
    exact congrArg (· ≫ y) (specGeometricFrobenius_hom_comp_specAlgebraicClosure k)⟩

set_option maxHeartbeats 1250000 in
lemma geo_coord (v : points d j y) :
    (fibEquiv d j _ (geo d j y v)).val = (geometricFrobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)) ((fibEquiv d j _ v).val) := by
  have e : coord d j _ (geo d j y v) =
      ((geometricFrobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))).toRingEquiv.toRingHom.comp (coord d j _ v) := by
    apply inj
    rw [sm_comp,coord,coord,sm_ev,sm_ev]
    change (((specGeometricFrobenius k).asIso.hom) ≫ v.val) ≫ z d j = _
    rw [specGeometricFrobenius_hom,Category.assoc]
    rfl
  exact DFunLike.congr_fun e (x d)

set_option maxHeartbeats 1250000 in
lemma fixed_iff (v : points d j y) :
    geo d j y v = v ↔ (fibEquiv d j _ v).val ∈ Set.range (algebraMap k (AlgebraicClosure k)) := by
  rw [← (fibEquiv d j _).injective.eq_iff,Subtype.ext_iff,geo_coord,
    ← frobeniusAlgEquivOfAlgebraic_apply_eq_self_iff]
  let ψ := frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  change ψ.symm _ = _ ↔ ψ _ = _
  rw [AlgEquiv.symm_apply_eq, eq_comm]

set_option maxHeartbeats 1250000 in
lemma eval_change : ev ((sm (algebraMap k (AlgebraicClosure k)) ≫ y) ≫ j) = ((algebraMap k (AlgebraicClosure k))).comp (ev (y ≫ j)) := by
  apply inj
  rw [sm_ev,sm_comp,sm_ev,Category.assoc]

set_option maxHeartbeats 1250000 in
def rat (v : fiber d j y) : points d j y :=
  (fibEquiv d j _).symm ⟨(algebraMap k (AlgebraicClosure k)) (fibEquiv d j y v).val, by
    rw [← map_pow,(fibEquiv d j y v).property,eval_change];rfl⟩

set_option maxHeartbeats 1250000 in
lemma rat_coord (v : fiber d j y) :
    (fibEquiv d j _ (rat d j y v)).val = (algebraMap k (AlgebraicClosure k)) (fibEquiv d j y v).val :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

set_option maxHeartbeats 1250000 in
def fixedEquiv : fiber d j y ≃ {v : points d j y // geo d j y v = v} := by
  refine Equiv.ofBijective (fun u => ⟨rat d j y u,(fixed_iff d j y _).mpr
      ⟨_, (rat_coord d j y u).symm⟩⟩) ⟨?_,?_⟩
  · intro u v e
    have h : rat d j y u = rat d j y v := congrArg Subtype.val e
    apply (fibEquiv d j y).injective
    apply Subtype.ext
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [← rat_coord, ← rat_coord, h]
  · rintro ⟨v,h⟩
    obtain ⟨t,ht⟩ := (fixed_iff d j y v).mp h
    have hsq : t ^ 2 = ev (y ≫ j) d := by
      apply (algebraMap k (AlgebraicClosure k)).injective
      rw [map_pow,ht,(fibEquiv d j _ v).property,eval_change];rfl
    let w : {z : k // z^2 = ev (y ≫ j) d} := ⟨t,hsq⟩
    refine ⟨(fibEquiv d j y).symm w,Subtype.ext ?_⟩
    apply (fibEquiv d j _).injective
    apply Subtype.ext
    change (fibEquiv d j _ (rat d j y _)).val = (fibEquiv d j _ v).val
    rw [rat_coord,Equiv.apply_symm_apply]; exact ht


end
end AstraPellet


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPelletLocal
section
section
open CategoryTheory AlgebraicGeometry AstraK2
open scoped Classical
namespace AstraPellet
noncomputable section

variable {k R : Type} [Field k] [Fintype k] [CommRing R] {Y : Scheme} (d : R) (j : Y ⟶ sp R)
  (y : sp k ⟶ Y)
set_option maxHeartbeats 1200000 in
def pointEnumeration : Fintype (points d j y) := by
  refine @Fintype.ofFinite (points d j y) ?_
  obtain ⟨u⟩ := AstraK2.inhabited d j (sm (algebraMap k (AlgebraicClosure k)) ≫ y)
  let v : points d j y := ⟨u.val ≫ deck d j, by rw [Category.assoc,deckπ];exact u.property⟩
  apply Finite.of_surjective (fun b : Bool => if b then u else v)
  intro w
  rcases AstraK2.transitive d j _ u w with h|h
  · exact ⟨true,h.symm⟩
  · exact ⟨false,Subtype.ext h.symm⟩

variable (C : Type) [CommRing C]
set_option maxHeartbeats 1200000 in
def permutationF : Matrix (points d j y) (points d j y) C :=
  Matrix.of (fun u v => if geo d j y u = v then 1 else 0)

set_option maxHeartbeats 1200000 in
def localDiff : C :=
  letI := pointEnumeration d j y
  (permutationF d j y C).trace - 1

set_option maxHeartbeats 1200000 in
lemma trace_is_fiber :
    localDiff d j y C = (Nat.card (fiber d j y) : C) - 1 := by
  letI := pointEnumeration d j y
  rw [localDiff,Nat.card_congr (fixedEquiv d j y),Nat.card_eq_fintype_card,
      Fintype.card_subtype,Matrix.trace]
  simp only [permutationF, Matrix.diag_apply, Matrix.of_apply, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 1200000 in
theorem signed_trace (g : Y ⟶ sp k) [Fintype (RP g)] :
    ∑ y : RP g, localDiff d j y.val C =
      (Nat.card (RP (π d j ≫ g)) : C) - (Nat.card (RP g) : C) := by
  letI : (x : RP g) → Fintype (fiber d j x.val) := fun x =>
    Fintype.ofEquiv _ (fibEquiv d j x.val).symm
  simp only [trace_is_fiber, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.card_congr (rpEquiv d j g),
    Nat.card_eq_fintype_card,Fintype.card_sigma, Nat.cast_sum]


end
end AstraPellet


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSMkAffine
section

end
