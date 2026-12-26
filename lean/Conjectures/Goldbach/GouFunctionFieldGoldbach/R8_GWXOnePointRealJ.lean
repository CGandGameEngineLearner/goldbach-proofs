import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncD1
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.Basic

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_GWXOnePointRealD1
section
section





open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Polynomial MvPolynomial
open GouGWXOnePointD1Stalk GouGWXOnePointD1FactorAndDescent


namespace GouGWXOnePointRealD1



abbrev CoordX0 (k : Type*) [CommRing k] (L : ℕ) := MvPolynomial (Fin L) k



abbrev AmbPoly0 (k : Type*) [CommRing k] (L j : ℕ) := MvPolynomial (Fin L ⊕ Fin j) k


noncomputable section


universe u


section RealGWXObject


variable {k : Type u} [Field k]
variable (L : ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)






def Wpoly0Poly (L j : ℕ) : (AmbPoly0 k L j)[X] :=
  ∑ ℓ : Fin L, Polynomial.monomial ℓ.1 (MvPolynomial.X (Sum.inl ℓ))



def Fpoly0Poly {L j s : ℕ} (a b : Fin s → k[X]) (i : Fin s) : (AmbPoly0 k L j)[X] :=
  (a i).map (MvPolynomial.C : k →+* AmbPoly0 k L j) * Wpoly0Poly (k := k) L j +
    (b i).map (MvPolynomial.C : k →+* AmbPoly0 k L j)



def markIdeal0Poly (j : ℕ) (ν : Fin j) : Ideal (AmbPoly0 k L j) :=
  (⨅ i : Fin s,
      Ideal.span (Set.insert
        ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
        {(Fpoly0Poly (k := k) (L := L) (j := j) a b i).derivative.eval
          (MvPolynomial.X (Sum.inr ν))})) ⊓
    Ideal.span (Set.insert
      ((D.map (MvPolynomial.C : k →+* AmbPoly0 k L j)).eval (MvPolynomial.X (Sum.inr ν)))
      {(Fpoly0Poly (k := k) (L := L) (j := j) a b ⟨0, hs⟩).eval
        (MvPolynomial.X (Sum.inr ν))})



def incidencePolyIdeal0 (j : ℕ) : Ideal (AmbPoly0 k L j) :=
  ⨆ ν : Fin j, markIdeal0Poly (k := k) L a b D hs j ν



def reindexAmbPoly0 {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    AmbPoly0 k L j₁ →ₐ[k] AmbPoly0 k L j₂ :=
  MvPolynomial.rename (Sum.map id f)


lemma map_Wpoly0Poly_reindex {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    (Wpoly0Poly (k := k) L j₁).map (reindexAmbPoly0 (k := k) (L := L) f).toRingHom =
      Wpoly0Poly (k := k) L j₂ := by
  simp [Wpoly0Poly, reindexAmbPoly0, Polynomial.map_sum, Polynomial.map_monomial]


lemma map_Fpoly0Poly_reindex {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) (i : Fin s) :
    (Fpoly0Poly (k := k) (L := L) (j := j₁) a b i).map
        (reindexAmbPoly0 (k := k) (L := L) f).toRingHom =
      Fpoly0Poly (k := k) (L := L) (j := j₂) a b i := by
  have hC : (reindexAmbPoly0 (k := k) (L := L) f).toRingHom.comp
      (MvPolynomial.C : k →+* AmbPoly0 k L j₁) = (MvPolynomial.C : k →+* AmbPoly0 k L j₂) := by
    ext c; simp [reindexAmbPoly0]
  simp only [Fpoly0Poly, Polynomial.map_add, Polynomial.map_mul, map_Wpoly0Poly_reindex,
    Polynomial.map_map, hC]


lemma map_markIdeal0Poly_reindex_le {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) (ν : Fin j₁) :
    Ideal.map (reindexAmbPoly0 (k := k) (L := L) f).toRingHom
        (markIdeal0Poly (k := k) L a b D hs j₁ ν) ≤
      markIdeal0Poly (k := k) L a b D hs j₂ (f ν) := by
  let φ := (reindexAmbPoly0 (k := k) (L := L) f).toRingHom
  have hX : φ (MvPolynomial.X (Sum.inr ν)) = MvPolynomial.X (Sum.inr (f ν)) := by
    simp [φ, reindexAmbPoly0]
  have hD : (D.map (MvPolynomial.C : k →+* AmbPoly0 k L j₁)).map φ =
      D.map (MvPolynomial.C : k →+* AmbPoly0 k L j₂) := by
    rw [Polynomial.map_map]; congr 1; ext c; simp [φ, reindexAmbPoly0]
  refine le_inf ?_ ?_
  · refine le_iInf fun i ↦ ?_
    refine le_trans (Ideal.map_mono (inf_le_left.trans (iInf_le _ i))) ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl
    · have hev : φ ((Fpoly0Poly (k := k) (L := L) (j := j₁) a b i).eval (MvPolynomial.X (Sum.inr ν))) =
          (Fpoly0Poly (k := k) (L := L) (j := j₂) a b i).eval (MvPolynomial.X (Sum.inr (f ν))) := by
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, map_Fpoly0Poly_reindex, hX]
      rw [hev]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · have hev : φ ((Fpoly0Poly (k := k) (L := L) (j := j₁) a b i).derivative.eval
            (MvPolynomial.X (Sum.inr ν))) =
          (Fpoly0Poly (k := k) (L := L) (j := j₂) a b i).derivative.eval
            (MvPolynomial.X (Sum.inr (f ν))) := by
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, ← Polynomial.derivative_map, map_Fpoly0Poly_reindex, hX]
      rw [hev]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · refine le_trans (Ideal.map_mono inf_le_right) ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl
    · have hev : φ ((D.map (MvPolynomial.C : k →+* AmbPoly0 k L j₁)).eval
            (MvPolynomial.X (Sum.inr ν))) =
          (D.map (MvPolynomial.C : k →+* AmbPoly0 k L j₂)).eval (MvPolynomial.X (Sum.inr (f ν))) := by
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, hD, hX]
      rw [hev]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · have hev : φ ((Fpoly0Poly (k := k) (L := L) (j := j₁) a b ⟨0, hs⟩).eval
            (MvPolynomial.X (Sum.inr ν))) =
          (Fpoly0Poly (k := k) (L := L) (j := j₂) a b ⟨0, hs⟩).eval
            (MvPolynomial.X (Sum.inr (f ν))) := by
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, map_Fpoly0Poly_reindex, hX]
      rw [hev]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)


lemma map_incidencePolyIdeal0_reindex_le {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    Ideal.map (reindexAmbPoly0 (k := k) (L := L) f).toRingHom
        (incidencePolyIdeal0 (k := k) L a b D hs j₁) ≤
      incidencePolyIdeal0 (k := k) L a b D hs j₂ := by
  rw [incidencePolyIdeal0, Ideal.map_iSup]
  exact iSup_le fun ν ↦ (map_markIdeal0Poly_reindex_le L a b D hs f ν).trans (le_iSup _ (f ν))






abbrev R_Z : Type u := AmbPoly0 k L 1 ⧸ incidencePolyIdeal0 (k := k) L a b D hs 1
abbrev R_P : Type u := AmbPoly0 k L 2 ⧸ incidencePolyIdeal0 (k := k) L a b D hs 2



def reindexQuotRingHom {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    (AmbPoly0 k L j₁ ⧸ incidencePolyIdeal0 (k := k) L a b D hs j₁) →+*
      (AmbPoly0 k L j₂ ⧸ incidencePolyIdeal0 (k := k) L a b D hs j₂) :=
  Ideal.quotientMap _ (reindexAmbPoly0 (k := k) (L := L) f).toRingHom
    (by
      intro x hx
      exact map_incidencePolyIdeal0_reindex_le L a b D hs f (Ideal.mem_map_of_mem _ hx))


lemma reindexQuotRingHom_comp {j₁ j₂ j₃ : ℕ} (f : Fin j₁ → Fin j₂) (g : Fin j₂ → Fin j₃) :
    (reindexQuotRingHom (k := k) L a b D hs g).comp
        (reindexQuotRingHom (k := k) L a b D hs f) =
      reindexQuotRingHom (k := k) L a b D hs (g ∘ f) := by
  apply Ideal.Quotient.ringHom_ext
  ext v
  · simp [reindexQuotRingHom, reindexAmbPoly0]
  · cases v <;> simp [reindexQuotRingHom, reindexAmbPoly0]


lemma reindexQuotRingHom_id {j : ℕ} :
    reindexQuotRingHom (k := k) L a b D hs (id : Fin j → Fin j) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  ext v
  · simp [reindexQuotRingHom, reindexAmbPoly0]
  · cases v <;> simp [reindexQuotRingHom, reindexAmbPoly0]



def baseToQuot (j : ℕ) :
    CoordX0 k L →+* (AmbPoly0 k L j ⧸ incidencePolyIdeal0 (k := k) L a b D hs j) :=
  (Ideal.Quotient.mk _).comp (MvPolynomial.rename Sum.inl).toRingHom


lemma reindexQuotRingHom_comp_base {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    (reindexQuotRingHom (k := k) L a b D hs f).comp
        (baseToQuot (k := k) L a b D hs j₁) =
      baseToQuot (k := k) L a b D hs j₂ := by
  ext v <;> simp [reindexQuotRingHom, baseToQuot, reindexAmbPoly0]






def π₁RingHom : R_Z (k := k) L a b D hs →+* R_P (k := k) L a b D hs :=
  reindexQuotRingHom L a b D hs (fun _ : Fin 1 ↦ (0 : Fin 2))


def π₂RingHom : R_Z (k := k) L a b D hs →+* R_P (k := k) L a b D hs :=
  reindexQuotRingHom L a b D hs (fun _ : Fin 1 ↦ (1 : Fin 2))


def ΔRingHom : R_P (k := k) L a b D hs →+* R_Z (k := k) L a b D hs :=
  reindexQuotRingHom L a b D hs (fun _ : Fin 2 ↦ (0 : Fin 1))


def swapFin2 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0


lemma swapFin2_comp_swapFin2 : swapFin2 ∘ swapFin2 = id := by
  funext i; fin_cases i <;> rfl


def σPRingHom : R_P (k := k) L a b D hs →+* R_P (k := k) L a b D hs :=
  reindexQuotRingHom L a b D hs swapFin2


lemma σPRingHom_comp_σPRingHom :
    (σPRingHom L a b D hs).comp (σPRingHom L a b D hs) = RingHom.id _ := by
  rw [σPRingHom, reindexQuotRingHom_comp, swapFin2_comp_swapFin2, reindexQuotRingHom_id]


lemma σPRingHom_apply_σPRingHom (r : R_P (k := k) L a b D hs) :
    σPRingHom L a b D hs (σPRingHom L a b D hs r) = r :=
  RingHom.congr_fun (σPRingHom_comp_σPRingHom L a b D hs) r


lemma ΔRingHom_comp_π₁ :
    (ΔRingHom L a b D hs).comp (π₁RingHom L a b D hs) = RingHom.id _ := by
  rw [ΔRingHom, π₁RingHom, reindexQuotRingHom_comp]
  have h : (fun _ : Fin 2 ↦ (0 : Fin 1)) ∘ (fun _ : Fin 1 ↦ (0 : Fin 2)) = id := by
    funext i; fin_cases i; rfl
  rw [h, reindexQuotRingHom_id]


lemma ΔRingHom_comp_π₂ :
    (ΔRingHom L a b D hs).comp (π₂RingHom L a b D hs) = RingHom.id _ := by
  rw [ΔRingHom, π₂RingHom, reindexQuotRingHom_comp]
  have h : (fun _ : Fin 2 ↦ (0 : Fin 1)) ∘ (fun _ : Fin 1 ↦ (1 : Fin 2)) = id := by
    funext i; fin_cases i; rfl
  rw [h, reindexQuotRingHom_id]


lemma σPRingHom_comp_π₁ :
    (σPRingHom L a b D hs).comp (π₁RingHom L a b D hs) = π₂RingHom L a b D hs := by
  rw [σPRingHom, π₁RingHom, π₂RingHom, reindexQuotRingHom_comp]; rfl


lemma σPRingHom_comp_π₂ :
    (σPRingHom L a b D hs).comp (π₂RingHom L a b D hs) = π₁RingHom L a b D hs := by
  rw [σPRingHom, π₂RingHom, π₁RingHom, reindexQuotRingHom_comp]; rfl



def x0P : R_P (k := k) L a b D hs :=
  Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (0 : Fin 2)))


def x1P : R_P (k := k) L a b D hs :=
  Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (1 : Fin 2)))


def δP : R_P (k := k) L a b D hs :=
  x0P L a b D hs - x1P L a b D hs


lemma σPRingHom_x0P : σPRingHom L a b D hs (x0P L a b D hs) = x1P L a b D hs := by
  simp [σPRingHom, x0P, x1P, reindexQuotRingHom, reindexAmbPoly0, swapFin2]


lemma σPRingHom_x1P : σPRingHom L a b D hs (x1P L a b D hs) = x0P L a b D hs := by
  simp [σPRingHom, x0P, x1P, reindexQuotRingHom, reindexAmbPoly0, swapFin2]


lemma σPRingHom_δP : σPRingHom L a b D hs (δP L a b D hs) = -(δP L a b D hs) := by
  rw [δP, map_sub, σPRingHom_x0P, σPRingHom_x1P, neg_sub]


lemma ΔRingHom_δP : ΔRingHom L a b D hs (δP L a b D hs) = 0 := by
  simp [ΔRingHom, δP, x0P, x1P, reindexQuotRingHom, reindexAmbPoly0]



def R_PbarSubring : Subring (R_P (k := k) L a b D hs) :=
  { carrier := {r | σPRingHom L a b D hs r = r}
    , mul_mem' {r₁ r₂} h₁ h₂ := by change σPRingHom L a b D hs (r₁ * r₂) = r₁ * r₂; rw [map_mul, h₁, h₂]
    , one_mem' := map_one _
    , add_mem' {r₁ r₂} h₁ h₂ := by change σPRingHom L a b D hs (r₁ + r₂) = r₁ + r₂; rw [map_add, h₁, h₂]
    , zero_mem' := map_zero _
    , neg_mem' {r} h := by change σPRingHom L a b D hs (-r) = -r; rw [map_neg, h] }


abbrev R_Pbar : Type u := R_PbarSubring (k := k) L a b D hs




def e1Pbar : R_Pbar (k := k) L a b D hs :=
  ⟨x0P L a b D hs + x1P L a b D hs, by
    change σPRingHom L a b D hs (x0P L a b D hs + x1P L a b D hs) = _
    rw [map_add, σPRingHom_x0P, σPRingHom_x1P, add_comm]⟩


def e2Pbar : R_Pbar (k := k) L a b D hs :=
  ⟨x0P L a b D hs * x1P L a b D hs, by
    change σPRingHom L a b D hs (x0P L a b D hs * x1P L a b D hs) = _
    rw [map_mul, σPRingHom_x0P, σPRingHom_x1P, mul_comm]⟩


def dPbar : R_Pbar (k := k) L a b D hs :=
  ⟨(δP L a b D hs) ^ 2, by
    change σPRingHom L a b D hs ((δP L a b D hs) ^ 2) = _
    rw [map_pow, σPRingHom_δP]; ring⟩



def ϖBarRingHom : R_Pbar (k := k) L a b D hs →+* R_P (k := k) L a b D hs :=
  (R_PbarSubring L a b D hs).subtype


def qBarRingHom : CoordX0 k L →+* R_Pbar (k := k) L a b D hs :=
  (baseToQuot L a b D hs 2).codRestrict (R_PbarSubring L a b D hs) fun f ↦ by
    change σPRingHom L a b D hs (baseToQuot L a b D hs 2 f) = baseToQuot L a b D hs 2 f
    exact RingHom.congr_fun (reindexQuotRingHom_comp_base L a b D hs swapFin2) f



lemma finite_ϖBarRingHom : (ϖBarRingHom (k := k) L a b D hs).Finite := by
  classical
  let _ : Algebra (R_Pbar (k := k) L a b D hs) (R_P (k := k) L a b D hs) :=
    (ϖBarRingHom L a b D hs).toAlgebra
  change Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs)
  rw [Module.finite_def]
  refine ⟨{(1 : R_P L a b D hs), x0P L a b D hs}, ?_⟩
  rw [eq_top_iff]
  let S : Submodule (R_Pbar L a b D hs) (R_P L a b D hs) :=
    Submodule.span (R_Pbar L a b D hs) ({(1 : R_P L a b D hs), x0P L a b D hs} : Finset (R_P L a b D hs))
  have h1 : (1 : R_P L a b D hs) ∈ S := Submodule.subset_span (by simp)
  have hx0 : x0P L a b D hs ∈ S := Submodule.subset_span (by simp)
  have hx0sq : x0P L a b D hs * x0P L a b D hs ∈ S := by
    have hq : x0P L a b D hs * x0P L a b D hs =
        (e1Pbar L a b D hs) • x0P L a b D hs - (e2Pbar L a b D hs) • (1 : R_P L a b D hs) := by
      change x0P L a b D hs * x0P L a b D hs =
        (x0P L a b D hs + x1P L a b D hs) * x0P L a b D hs - (x0P L a b D hs * x1P L a b D hs) * 1
      ring
    rw [hq]
    exact S.sub_mem (S.smul_mem _ hx0) (S.smul_mem _ h1)
  have hmul : ∀ u v : R_P L a b D hs, u ∈ S → v ∈ S → u * v ∈ S := by
    intro u v hu hv
    have hmem : ∀ z ∈ S, ∃ c₁ c₂ : R_Pbar L a b D hs, z = c₁ • (1 : R_P L a b D hs) + c₂ • x0P L a b D hs := by
      intro z hz
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair] at hz
      obtain ⟨c₁, c₂, h⟩ := hz
      exact ⟨c₁, c₂, h.symm⟩
    obtain ⟨a₁, a₂, rfl⟩ := hmem u hu
    obtain ⟨b₁, b₂, rfl⟩ := hmem v hv
    have hexp : (a₁ • (1 : R_P L a b D hs) + a₂ • x0P L a b D hs) *
          (b₁ • (1 : R_P L a b D hs) + b₂ • x0P L a b D hs) =
        (a₁ * b₁) • (1 : R_P L a b D hs) + (a₁ * b₂ + a₂ * b₁) • x0P L a b D hs +
          (a₂ * b₂) • (x0P L a b D hs * x0P L a b D hs) := by
      change (a₁.1 * 1 + a₂.1 * x0P L a b D hs) * (b₁.1 * 1 + b₂.1 * x0P L a b D hs) =
        (a₁.1 * b₁.1) * 1 + (a₁.1 * b₂.1 + a₂.1 * b₁.1) * x0P L a b D hs +
        (a₂.1 * b₂.1) * (x0P L a b D hs * x0P L a b D hs)
      ring
    rw [hexp]
    exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ hx0)) (S.smul_mem _ hx0sq)
  intro r htop
  clear htop
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs 2) (MvPolynomial.C c) =
        (⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by
          change σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.C c)) = _
          simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]⟩ : R_Pbar L a b D hs) • (1 : R_P L a b D hs) := by
      change _ = _ * 1; rw [mul_one]; rfl
    rw [hc]; exact S.smul_mem _ h1
  | add p q hp hq =>
    rw [map_add]; exact S.add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine hmul _ _ hp ?_
    rcases v with ℓ | i
    · have hℓ : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs 2) (MvPolynomial.X (Sum.inl ℓ)) =
          (qBarRingHom L a b D hs (MvPolynomial.X ℓ)) • (1 : R_P L a b D hs) := by
        change _ = (baseToQuot L a b D hs 2 (MvPolynomial.X ℓ)) * 1
        simp [baseToQuot]
      rw [hℓ]; exact S.smul_mem _ h1
    · fin_cases i
      · exact hx0
      · have hx1 : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs 2) (MvPolynomial.X (Sum.inr (1 : Fin 2))) =
            (e1Pbar L a b D hs) • (1 : R_P L a b D hs) - x0P L a b D hs := by
          change x1P L a b D hs = (x0P L a b D hs + x1P L a b D hs) * 1 - x0P L a b D hs
          ring
        change Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs 2) (MvPolynomial.X (Sum.inr (1 : Fin 2))) ∈ S
        rw [hx1]; exact S.sub_mem (S.smul_mem _ h1) hx0




abbrev R_U : Type u := Localization.Away (δP (k := k) L a b D hs)
abbrev R_I2 : Type u := Localization.Away (dPbar (k := k) L a b D hs)



def ϖRingHom : R_I2 (k := k) L a b D hs →+* R_U (k := k) L a b D hs :=
  IsLocalization.Away.lift (dPbar L a b D hs)
    (g := (algebraMap (R_P L a b D hs) (R_U L a b D hs)).comp (ϖBarRingHom L a b D hs))
    (by
      change IsUnit (algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ 2))
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)).pow 2)



def σURingHom : R_U (k := k) L a b D hs →+* R_U (k := k) L a b D hs :=
  IsLocalization.Away.lift (δP L a b D hs)
    (g := (algebraMap (R_P L a b D hs) (R_U L a b D hs)).comp (σPRingHom L a b D hs))
    (by
      change IsUnit (algebraMap (R_P L a b D hs) (R_U L a b D hs) (σPRingHom L a b D hs (δP L a b D hs)))
      rw [σPRingHom_δP, map_neg]
      exact (IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)).neg)


lemma σURingHom_comp_σURingHom :
    (σURingHom L a b D hs).comp (σURingHom L a b D hs) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (δP L a b D hs))
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply, RingHom.id_apply, σURingHom]
  rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, σPRingHom_apply_σPRingHom]


lemma σURingHom_comp_ϖRingHom :
    (σURingHom L a b D hs).comp (ϖRingHom L a b D hs) = ϖRingHom L a b D hs := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPbar L a b D hs))
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply, ϖRingHom, σURingHom]
  rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, IsLocalization.Away.lift_eq,
    RingHom.comp_apply]
  congr 1
  exact r.2



lemma finite_ϖRingHom : (ϖRingHom (k := k) L a b D hs).Finite := by
  classical
  let _ : Algebra (R_I2 L a b D hs) (R_U L a b D hs) := (ϖRingHom L a b D hs).toAlgebra
  let _ : Algebra (R_Pbar L a b D hs) (R_P L a b D hs) := (ϖBarRingHom L a b D hs).toAlgebra
  change Module.Finite (R_I2 L a b D hs) (R_U L a b D hs)
  have hfinP : Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs) := finite_ϖBarRingHom L a b D hs
  obtain ⟨sP, hsP⟩ := Module.finite_def.mp hfinP
  rw [Module.finite_def]
  refine ⟨sP.image (algebraMap (R_P L a b D hs) (R_U L a b D hs)), ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨r, s_pow⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (δP L a b D hs)) z
  obtain ⟨n, hn⟩ := s_pow.2
  dsimp only at hz
  rw [← hn] at hz

  have hmem : r * (δP L a b D hs) ^ n ∈ Submodule.span (R_Pbar L a b D hs) (sP : Set (R_P L a b D hs)) := by
    rw [hsP]; trivial
  rw [Finsupp.mem_span_iff_linearCombination] at hmem
  obtain ⟨c, hc⟩ := hmem
  let invdn : R_I2 L a b D hs := IsLocalization.mk' (R_I2 L a b D hs) 1 (⟨(dPbar L a b D hs) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (dPbar L a b D hs))
  have hinvdn_map : ϖRingHom L a b D hs invdn *
      algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n) = 1 := by
    have hd_val : ((dPbar L a b D hs) ^ n).1 = (δP L a b D hs) ^ n * (δP L a b D hs) ^ n := by
      change ((δP L a b D hs) ^ 2) ^ n = _; ring
    have hmk : invdn * algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) ((dPbar L a b D hs) ^ n) = 1 := by
      rw [mul_comm]
      exact (IsLocalization.mk'_spec' (R_I2 L a b D hs) 1 (⟨(dPbar L a b D hs) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (dPbar L a b D hs))).trans (map_one _)
    have hmap := congrArg (ϖRingHom L a b D hs) hmk
    rw [map_mul, map_one] at hmap
    have hcomp : ϖRingHom L a b D hs (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) ((dPbar L a b D hs) ^ n)) =
        algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n) := by
      simp only [ϖRingHom, IsLocalization.Away.lift_eq, RingHom.comp_apply]
      congr 1
    rwa [hcomp] at hmap
  have hz_eq : z = ϖRingHom L a b D hs invdn *
      algebraMap (R_P L a b D hs) (R_U L a b D hs) (r * (δP L a b D hs) ^ n) := by
    have hu : IsUnit (algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n)) := by
      rw [map_mul, map_pow]
      exact ((IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)).pow n).mul
        ((IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)).pow n)
    apply hu.mul_right_cancel
    calc z * algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n)
        = (z * algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n)) *
            algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n) := by
          rw [map_mul, mul_assoc]
      _ = algebraMap (R_P L a b D hs) (R_U L a b D hs) (r * (δP L a b D hs) ^ n) := by
          rw [hz, map_mul]
      _ = 1 * algebraMap (R_P L a b D hs) (R_U L a b D hs) (r * (δP L a b D hs) ^ n) := by rw [one_mul]
      _ = (ϖRingHom L a b D hs invdn *
            algebraMap (R_P L a b D hs) (R_U L a b D hs) (r * (δP L a b D hs) ^ n)) *
            algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n) := by
          rw [← hinvdn_map]; ring
  rw [hz_eq, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  have hterm : ϖRingHom L a b D hs invdn *
        algebraMap (R_P L a b D hs) (R_U L a b D hs) (c x • (x : R_P L a b D hs)) =
      (invdn * algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) (c x)) •
        algebraMap (R_P L a b D hs) (R_U L a b D hs) (x : R_P L a b D hs) := by
    change ϖRingHom L a b D hs invdn *
        algebraMap (R_P L a b D hs) (R_U L a b D hs) ((c x).1 * x.1) =
      ϖRingHom L a b D hs (invdn * algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) (c x)) *
        algebraMap (R_P L a b D hs) (R_U L a b D hs) x.1
    rw [map_mul, map_mul, mul_assoc]
    congr 2
    simp [ϖRingHom, IsLocalization.Away.lift_eq, ϖBarRingHom]
  rw [hterm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ x.2)))



lemma isPushout_localizationSquare :
    IsPushout
      (CommRingCat.ofHom (ϖBarRingHom (k := k) L a b D hs))
      (CommRingCat.ofHom (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs)))
      (CommRingCat.ofHom (algebraMap (R_P L a b D hs) (R_U L a b D hs)))
      (CommRingCat.ofHom (ϖRingHom L a b D hs)) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk ?_ ?_ ?_ ?_ ?_)
  · apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    simp [ϖRingHom]
  · intro s
    let fP : R_P L a b D hs →+* s.pt := s.inl.hom
    let fI : R_I2 L a b D hs →+* s.pt := s.inr.hom
    have hsq : ∀ r : R_Pbar L a b D hs,
        fP (ϖBarRingHom L a b D hs r) = fI (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) r) :=
      fun r ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
    have huδ : IsUnit (fP (δP L a b D hs)) := by
      have hu2 : IsUnit (fP (δP L a b D hs) * fP (δP L a b D hs)) := by
        rw [← sq, ← map_pow]
        change IsUnit (fP (ϖBarRingHom L a b D hs (dPbar L a b D hs)))
        rw [hsq]
        exact (IsLocalization.Away.algebraMap_isUnit (dPbar L a b D hs)).map fI
      exact isUnit_of_mul_isUnit_left hu2
    exact CommRingCat.ofHom (IsLocalization.Away.lift (δP L a b D hs) huδ)
  · intro s
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    simp
  · intro s
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (dPbar L a b D hs))
    apply RingHom.ext; intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, ϖRingHom,
      IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
  · intro s m hml _
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (δP L a b D hs))
    apply RingHom.ext; intro r
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hml) r





abbrev Y_gwx : Scheme.{u} := Spec (.of (CoordX0 k L))
abbrev Z_gwx : Scheme.{u} := Spec (.of (R_Z (k := k) L a b D hs))
abbrev P_gwx : Scheme.{u} := Spec (.of (R_P (k := k) L a b D hs))
abbrev U2_gwx : Scheme.{u} := Spec (.of (R_U (k := k) L a b D hs))
abbrev Pbar_gwx : Scheme.{u} := Spec (.of (R_Pbar (k := k) L a b D hs))
abbrev I2_gwx : Scheme.{u} := Spec (.of (R_I2 (k := k) L a b D hs))


def p_gwx : Z_gwx L a b D hs ⟶ Y_gwx (k := k) (L := L) :=
  Spec.map (CommRingCat.ofHom (baseToQuot L a b D hs 1))


def q_gwx : P_gwx L a b D hs ⟶ Y_gwx (k := k) (L := L) :=
  Spec.map (CommRingCat.ofHom (baseToQuot L a b D hs 2))


def π1_gwx : P_gwx L a b D hs ⟶ Z_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (π₁RingHom L a b D hs))


def π2_gwx : P_gwx L a b D hs ⟶ Z_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (π₂RingHom L a b D hs))


def Δ_gwx : Z_gwx L a b D hs ⟶ P_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (ΔRingHom L a b D hs))


def jU_gwx : U2_gwx L a b D hs ⟶ P_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (algebraMap (R_P L a b D hs) (R_U L a b D hs)))


def ϖ_gwx : U2_gwx L a b D hs ⟶ I2_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (ϖRingHom L a b D hs))


def ϖbar_gwx : P_gwx L a b D hs ⟶ Pbar_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (ϖBarRingHom L a b D hs))


def jI_gwx : I2_gwx L a b D hs ⟶ Pbar_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs)))


def qbar_gwx : Pbar_gwx L a b D hs ⟶ Y_gwx (k := k) (L := L) :=
  Spec.map (CommRingCat.ofHom (qBarRingHom L a b D hs))


def σU_gwx : U2_gwx L a b D hs ⟶ U2_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (σURingHom L a b D hs))


def σP_gwx : P_gwx L a b D hs ⟶ P_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (σPRingHom L a b D hs))


instance isFinite_Δ_gwx : IsFinite (Δ_gwx (k := k) L a b D hs) := by
  rw [Δ_gwx, IsFinite.SpecMap_iff]
  apply RingHom.Finite.of_surjective
  intro z
  exact ⟨π₁RingHom L a b D hs z, RingHom.congr_fun (ΔRingHom_comp_π₁ L a b D hs) z⟩


instance isOpenImmersion_jU_gwx : IsOpenImmersion (jU_gwx (k := k) L a b D hs) :=
  IsOpenImmersion.of_isLocalization (δP L a b D hs)


instance isOpenImmersion_jI_gwx : IsOpenImmersion (jI_gwx (k := k) L a b D hs) :=
  IsOpenImmersion.of_isLocalization (dPbar L a b D hs)


instance isFinite_ϖbar_gwx : IsFinite (ϖbar_gwx (k := k) L a b D hs) := by
  rw [ϖbar_gwx, IsFinite.SpecMap_iff]
  exact finite_ϖBarRingHom L a b D hs


instance isFinite_ϖ_gwx : IsFinite (ϖ_gwx (k := k) L a b D hs) := by
  rw [ϖ_gwx, IsFinite.SpecMap_iff]
  exact finite_ϖRingHom L a b D hs


instance isFinite_σU_gwx : IsFinite (σU_gwx (k := k) L a b D hs) := by
  rw [σU_gwx, IsFinite.SpecMap_iff]
  apply RingHom.Finite.of_surjective
  intro z
  exact ⟨σURingHom L a b D hs z, RingHom.congr_fun (σURingHom_comp_σURingHom L a b D hs) z⟩


lemma isPullback_gwx :
    IsPullback (jU_gwx L a b D hs) (ϖ_gwx L a b D hs) (ϖbar_gwx L a b D hs) (jI_gwx L a b D hs) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_localizationSquare L a b D hs)





lemma disjoint_jU_Δ_gwx :
    Disjoint (Set.range (jU_gwx L a b D hs).base) (Set.range (Δ_gwx L a b D hs).base) := by
  rw [Set.disjoint_left]
  rintro x ⟨u, hu⟩ ⟨z, hz⟩
  have h1 : δP L a b D hs ∈ x.asIdeal := by
    rw [← hz]
    change ΔRingHom L a b D hs (δP L a b D hs) ∈ z.asIdeal
    rw [ΔRingHom_δP]
    exact z.asIdeal.zero_mem
  have h2 : δP L a b D hs ∉ x.asIdeal := by
    rw [← hu]
    intro hmem
    have hu_unit : IsUnit (algebraMap (R_P L a b D hs) (R_U L a b D hs) (δP L a b D hs)) :=
      IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)
    exact u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem u.asIdeal hmem hu_unit)
  exact h2 h1


lemma lift_outside_jU_gwx (x : P_gwx L a b D hs)
    (hx : ((P_gwx L a b D hs).algClosurePoint x).base (IsLocalRing.closedPoint _) ∉
      Set.range (jU_gwx L a b D hs).base) :
    ∃ t : Spec (.of (AlgebraicClosure ((P_gwx L a b D hs).residueField x))) ⟶ Z_gwx L a b D hs,
      t ≫ Δ_gwx L a b D hs = (P_gwx L a b D hs).algClosurePoint x := by
  let Ω := AlgebraicClosure ((P_gwx L a b D hs).residueField x)
  let sPt := (P_gwx L a b D hs).algClosurePoint x
  let φ : R_P L a b D hs →+* Ω := (Scheme.Spec.preimage sPt).unop.hom
  have hsPt : Spec.map (CommRingCat.ofHom φ) = sPt := Scheme.Spec.map_preimage sPt
  have hφδ : φ (δP L a b D hs) = 0 := by
    by_contra hne
    have hu : IsUnit (φ (δP L a b D hs)) := isUnit_iff_ne_zero.mpr hne
    let φU : R_U L a b D hs →+* Ω := IsLocalization.Away.lift (δP L a b D hs) hu
    let uPt : Spec (.of Ω) ⟶ U2_gwx L a b D hs := Spec.map (CommRingCat.ofHom φU)
    have hfac : uPt ≫ jU_gwx L a b D hs = sPt := by
      dsimp only [uPt]; rw [← hsPt, jU_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      simp [φU]
    refine hx ⟨uPt.base (IsLocalRing.closedPoint _), ?_⟩
    exact congrArg (fun f : Spec (.of Ω) ⟶ P_gwx L a b D hs ↦ f.base (IsLocalRing.closedPoint _)) hfac
  have hφx : φ (x0P L a b D hs) = φ (x1P L a b D hs) := sub_eq_zero.mp (by rwa [← map_sub])
  let φZ : R_Z L a b D hs →+* Ω := φ.comp (π₁RingHom L a b D hs)
  refine ⟨Spec.map (CommRingCat.ofHom φZ), ?_⟩
  change Spec.map (CommRingCat.ofHom φZ) ≫ Δ_gwx L a b D hs = sPt
  rw [← hsPt, Δ_gwx, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext v
  · simp [φZ, π₁RingHom, ΔRingHom, reindexQuotRingHom, reindexAmbPoly0]
  · rcases v with ℓ | i
    · simp [φZ, π₁RingHom, ΔRingHom, reindexQuotRingHom, reindexAmbPoly0]
    · fin_cases i
      · simp [φZ, π₁RingHom, ΔRingHom, reindexQuotRingHom, reindexAmbPoly0]
      · simpa [φZ, π₁RingHom, ΔRingHom, reindexQuotRingHom, reindexAmbPoly0, x0P, x1P] using hφx


lemma nonempty_fiber_ϖ_gwx (x : I2_gwx L a b D hs) :
    Nonempty (Scheme.Hom.GeometricFiber (ϖ_gwx L a b D hs) ((I2_gwx L a b D hs).algClosurePoint x)) := by
  classical
  let Ω := AlgebraicClosure ((I2_gwx L a b D hs).residueField x)
  let iPt := (I2_gwx L a b D hs).algClosurePoint x
  let φI : R_I2 L a b D hs →+* Ω := (Scheme.Spec.preimage iPt).unop.hom
  have hiPt : Spec.map (CommRingCat.ofHom φI) = iPt := Scheme.Spec.map_preimage iPt
  let ψ : R_Pbar L a b D hs →+* Ω := φI.comp (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs))
  let _ : Algebra (R_Pbar L a b D hs) (R_P L a b D hs) := (ϖBarRingHom L a b D hs).toAlgebra
  have hint : Algebra.IsIntegral (R_Pbar L a b D hs) (R_P L a b D hs) :=
    haveI : Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs) := finite_ϖBarRingHom L a b D hs
    Algebra.IsIntegral.of_finite _ _
  have hinj : Function.Injective (algebraMap (R_Pbar L a b D hs) (R_P L a b D hs)) :=
    Subtype.val_injective
  let P : Ideal (R_Pbar L a b D hs) := RingHom.ker ψ
  have _ : P.IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQprime, hQover⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := R_Pbar L a b D hs) (S := R_P L a b D hs) P ⊥
      (by simp [Ideal.comap_bot_of_injective _ hinj])
  have _ : Q.IsPrime := hQprime

  let ψbar : R_Pbar L a b D hs ⧸ P →+* Ω := Ideal.Quotient.lift P ψ (fun _ h ↦ h)
  have hψbar_inj : Function.Injective ψbar := by
    have hz : ∀ a, ψbar a = 0 → a = 0 := by
      intro a ha
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    exact (RingHom.map_sub ψbar x y).trans (sub_eq_zero.mpr hxy)
  let inc : R_Pbar L a b D hs ⧸ P →+* R_P L a b D hs ⧸ Q :=
    Ideal.quotientMap Q (algebraMap (R_Pbar L a b D hs) (R_P L a b D hs)) (by rw [← hQover])
  have hinc_inj : Function.Injective inc := by
    have hz : ∀ a, inc a = 0 → a = 0 := by
      intro a ha
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [← hQover, Ideal.under_def, Ideal.mem_comap]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by change Ideal.Quotient.mk Q (algebraMap (R_Pbar L a b D hs) (R_P L a b D hs) r) = 0; exact ha)
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    exact (RingHom.map_sub inc x y).trans (sub_eq_zero.mpr hxy)
  let KP := FractionRing (R_Pbar L a b D hs ⧸ P)
  let KQ := FractionRing (R_P L a b D hs ⧸ Q)
  let ψK : KP →+* Ω := IsLocalization.lift (M := nonZeroDivisors (R_Pbar L a b D hs ⧸ P)) (g := ψbar)
    (fun y ↦ isUnit_iff_ne_zero.mpr (fun hy ↦ mem_nonZeroDivisors_iff_ne_zero.mp y.2
      (hψbar_inj (hy.trans (map_zero ψbar).symm))))
  let incK : KP →+* KQ := IsLocalization.map KQ inc
    (show nonZeroDivisors (R_Pbar L a b D hs ⧸ P) ≤ Submonoid.comap inc (nonZeroDivisors (R_P L a b D hs ⧸ Q)) from
      fun y hy ↦ by
        rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
        rw [mem_nonZeroDivisors_iff_ne_zero] at hy
        exact fun h ↦ hy (hinc_inj (h.trans (map_zero inc).symm)))
  let _ : Algebra KP KQ := incK.toAlgebra
  let _ : Algebra KP Ω := ψK.toAlgebra
  have halg : Algebra.IsAlgebraic KP KQ := by
    let _ : Algebra (R_Pbar L a b D hs ⧸ P) (R_P L a b D hs ⧸ Q) := inc.toAlgebra
    have hfinQ : Module.Finite (R_Pbar L a b D hs ⧸ P) (R_P L a b D hs ⧸ Q) := by
      have _ : Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs) := finite_ϖBarRingHom L a b D hs
      obtain ⟨sP, hsP⟩ := Module.finite_def.mp ‹Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs)›
      rw [Module.finite_def]
      refine ⟨sP.image (Ideal.Quotient.mk Q), ?_⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hmem : r ∈ Submodule.span (R_Pbar L a b D hs) (sP : Set (R_P L a b D hs)) := by
        rw [hsP]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun y _ ↦ ?_
      have ht : Ideal.Quotient.mk Q (c y • (y : R_P L a b D hs)) =
          (Ideal.Quotient.mk P (c y)) • Ideal.Quotient.mk Q (y : R_P L a b D hs) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
      rw [ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ y.2)))
    have hfinK : Module.Finite KP KQ := by
      obtain ⟨sQ, hsQ⟩ := Module.finite_def.mp hfinQ
      rw [Module.finite_def]
      refine ⟨sQ.image (algebraMap (R_P L a b D hs ⧸ Q) KQ), ?_⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨aQ, bQ⟩, hbQ⟩ := IsLocalization.surj (nonZeroDivisors (R_P L a b D hs ⧸ Q)) z

      have hintQ : IsIntegral (R_Pbar L a b D hs ⧸ P) bQ.1 :=
        (Algebra.IsIntegral.of_finite (R_Pbar L a b D hs ⧸ P) (R_P L a b D hs ⧸ Q)).isIntegral bQ.1
      obtain ⟨p, hp_monic, hp_eval⟩ := hintQ


      have hconst : ∃ c0 : R_Pbar L a b D hs ⧸ P, c0 ≠ 0 ∧ ∃ r0 : R_P L a b D hs ⧸ Q,
          inc c0 = bQ.1 * r0 := by
        have hex : ∃ n : ℕ, ∃ q : (R_Pbar L a b D hs ⧸ P)[X], q ≠ 0 ∧ q.natDegree = n ∧
            Polynomial.aeval bQ.1 q = 0 := ⟨p.natDegree, p, hp_monic.ne_zero, rfl, hp_eval⟩
        classical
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
        rw [inc.map_neg]
        exact (eq_neg_of_add_eq_zero_left h0).symm
      obtain ⟨c0, hc0, r0, hr0⟩ := hconst
      have hmem : aQ * r0 ∈ Submodule.span (R_Pbar L a b D hs ⧸ P) (sQ : Set _) := by
        rw [hsQ]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hmem
      obtain ⟨cf, hcf⟩ := hmem
      let c0inv : KP := (algebraMap (R_Pbar L a b D hs ⧸ P) KP c0)⁻¹
      have hz_eq : z = incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (aQ * r0) := by
        have hne : algebraMap (R_P L a b D hs ⧸ Q) KQ bQ.1 ≠ 0 := by
          rw [← map_zero (algebraMap (R_P L a b D hs ⧸ Q) KQ)]
          exact (IsFractionRing.injective (R_P L a b D hs ⧸ Q) KQ).ne (mem_nonZeroDivisors_iff_ne_zero.mp bQ.2)
        have hne2 : algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0) ≠ 0 := by
          simpa [map_zero] using (IsFractionRing.injective (R_P L a b D hs ⧸ Q) KQ).ne (fun h ↦ hc0 (hinc_inj (h.trans (map_zero inc).symm)))
        have hmul_inv : incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0) = 1 := by
          have : algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0) =
              incK (algebraMap (R_Pbar L a b D hs ⧸ P) KP c0) := by
            simp [incK, IsLocalization.map_eq]
          rw [this, ← map_mul, inv_mul_cancel₀, map_one]
          exact (by rw [← map_zero (algebraMap (R_Pbar L a b D hs ⧸ P) KP)]; exact (IsFractionRing.injective (R_Pbar L a b D hs ⧸ P) KP).ne hc0)
        apply mul_right_cancel₀ hne2
        calc z * algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0)
            = (z * algebraMap (R_P L a b D hs ⧸ Q) KQ bQ.1) *
                algebraMap (R_P L a b D hs ⧸ Q) KQ r0 := by rw [hr0, map_mul, mul_assoc]
          _ = algebraMap (R_P L a b D hs ⧸ Q) KQ (aQ * r0) := by rw [hbQ, map_mul]
          _ = (incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (aQ * r0)) *
                algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0) := by
              rw [mul_right_comm, hmul_inv, one_mul]
      have hsum : (algebraMap (R_P L a b D hs ⧸ Q) KQ)
          (∑ y ∈ cf.support, cf y • y.1) =
          ∑ y ∈ cf.support, (algebraMap (R_P L a b D hs ⧸ Q) KQ) (cf y • y.1) :=
        map_sum (algebraMap (R_P L a b D hs ⧸ Q) KQ).toAddMonoidHom
          (fun y ↦ cf y • y.1) cf.support
      rw [hz_eq, ← hcf, Finsupp.linearCombination_apply, Finsupp.sum, hsum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun y _ ↦ ?_
      have ht : incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (cf y • y.1) =
          (c0inv * algebraMap (R_Pbar L a b D hs ⧸ P) KP (cf y)) •
            algebraMap (R_P L a b D hs ⧸ Q) KQ y.1 := by
        change incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (inc (cf y) * y.1) =
          incK (c0inv * algebraMap (R_Pbar L a b D hs ⧸ P) KP (cf y)) *
            algebraMap (R_P L a b D hs ⧸ Q) KQ y.1
        rw [map_mul, map_mul, mul_assoc]
        congr 2
        simp [incK, IsLocalization.map_eq]
      rw [ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ y.2)))
    exact Algebra.IsAlgebraic.of_finite KP KQ
  let liftAlg : KQ →ₐ[KP] Ω := IsAlgClosed.lift
  let φP : R_P L a b D hs →+* Ω :=
    liftAlg.toRingHom.comp ((algebraMap (R_P L a b D hs ⧸ Q) KQ).comp (Ideal.Quotient.mk Q))
  have hφP_ext : φP.comp (ϖBarRingHom L a b D hs) = ψ := by
    ext r
    simp only [RingHom.comp_apply, φP]
    have h1 : (algebraMap (R_P L a b D hs ⧸ Q) KQ) (Ideal.Quotient.mk Q (ϖBarRingHom L a b D hs r)) =
        incK (algebraMap (R_Pbar L a b D hs ⧸ P) KP (Ideal.Quotient.mk P r)) := by
      have hinc_eq : inc (Ideal.Quotient.mk P r) = Ideal.Quotient.mk Q (ϖBarRingHom L a b D hs r) := rfl
      rw [← hinc_eq]
      exact (IsLocalization.map_eq _ _).symm
    rw [h1]
    have h2 := liftAlg.commutes (algebraMap (R_Pbar L a b D hs ⧸ P) KP (Ideal.Quotient.mk P r))
    change liftAlg (algebraMap KP KQ (algebraMap (R_Pbar L a b D hs ⧸ P) KP (Ideal.Quotient.mk P r))) = ψ r
    rw [h2]
    change ψK (algebraMap (R_Pbar L a b D hs ⧸ P) KP (Ideal.Quotient.mk P r)) = ψ r
    rw [IsLocalization.lift_eq]
    rfl
  have huδ : IsUnit (φP (δP L a b D hs)) := by
    have hu2 : IsUnit (φP (δP L a b D hs) * φP (δP L a b D hs)) := by
      rw [← sq, ← map_pow]
      change IsUnit ((φP.comp (ϖBarRingHom L a b D hs)) (dPbar L a b D hs))
      rw [hφP_ext]
      exact (IsLocalization.Away.algebraMap_isUnit (dPbar L a b D hs)).map φI
    exact isUnit_of_mul_isUnit_left hu2
  let φU : R_U L a b D hs →+* Ω := IsLocalization.Away.lift (δP L a b D hs) huδ
  refine ⟨⟨Spec.map (CommRingCat.ofHom φU), ?_⟩⟩
  change Spec.map (CommRingCat.ofHom φU) ≫ ϖ_gwx L a b D hs = iPt
  rw [← hiPt, ϖ_gwx, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPbar L a b D hs))
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, φU, ϖRingHom,
    IsLocalization.Away.lift_eq]
  exact RingHom.congr_fun hφP_ext r


lemma trans_fiber_ϖ_gwx (x : I2_gwx L a b D hs)
    (u₁ u₂ : Scheme.Hom.GeometricFiber (ϖ_gwx L a b D hs) ((I2_gwx L a b D hs).algClosurePoint x)) :
    u₂ = u₁ ∨ u₂.1 = u₁.1 ≫ σU_gwx L a b D hs := by
  let Ω := AlgebraicClosure ((I2_gwx L a b D hs).residueField x)
  let φ₁ : R_U L a b D hs →+* Ω := (Scheme.Spec.preimage u₁.1).unop.hom
  let φ₂ : R_U L a b D hs →+* Ω := (Scheme.Spec.preimage u₂.1).unop.hom
  have hu₁ : Spec.map (CommRingCat.ofHom φ₁) = u₁.1 := Scheme.Spec.map_preimage u₁.1
  have hu₂ : Spec.map (CommRingCat.ofHom φ₂) = u₂.1 := Scheme.Spec.map_preimage u₂.1
  have hagree_I : φ₁.comp (ϖRingHom L a b D hs) = φ₂.comp (ϖRingHom L a b D hs) := by
    have hspec : Spec.map (CommRingCat.ofHom (φ₁.comp (ϖRingHom L a b D hs))) =
        Spec.map (CommRingCat.ofHom (φ₂.comp (ϖRingHom L a b D hs))) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hu₁]
      change u₁.1 ≫ ϖ_gwx L a b D hs = Spec.map (CommRingCat.ofHom (φ₂.comp (ϖRingHom L a b D hs)))
      rw [u₁.2, ← u₂.2, ← hu₂]
      change Spec.map (CommRingCat.ofHom φ₂) ≫ Spec.map (CommRingCat.ofHom (ϖRingHom L a b D hs)) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.map_injective hspec)
  have hagree_Pbar : ∀ r : R_Pbar L a b D hs,
      φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) r.1) =
        φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) r.1) := by
    intro r
    have h := RingHom.congr_fun hagree_I (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) r)
    simpa [RingHom.comp_apply, ϖRingHom, IsLocalization.Away.lift_eq, ϖBarRingHom] using h

  let a₀ := φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs))
  let a₁ := φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs))
  let b₀ := φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs))
  have he1 : a₀ + a₁ = φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs + x1P L a b D hs)) := by
    have h := hagree_Pbar (e1Pbar L a b D hs)
    change φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs + x1P L a b D hs)) =
      φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs + x1P L a b D hs)) at h
    simpa [map_add, a₀, a₁] using h
  have he2 : a₀ * a₁ = φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs * x1P L a b D hs)) := by
    have h := hagree_Pbar (e2Pbar L a b D hs)
    change φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs * x1P L a b D hs)) =
      φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs * x1P L a b D hs)) at h
    simpa [map_mul, a₀, a₁] using h
  have hquad : (b₀ - a₀) * (b₀ - a₁) = 0 := by
    calc (b₀ - a₀) * (b₀ - a₁)
        = b₀ * b₀ - (a₀ + a₁) * b₀ + a₀ * a₁ := by ring
      _ = φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs)
            (x0P L a b D hs * x0P L a b D hs - (x0P L a b D hs + x1P L a b D hs) * x0P L a b D hs +
              x0P L a b D hs * x1P L a b D hs)) := by
          rw [he1, he2]; simp [b₀, map_add, map_sub, map_mul]
      _ = 0 := by
          have : x0P L a b D hs * x0P L a b D hs - (x0P L a b D hs + x1P L a b D hs) * x0P L a b D hs +
              x0P L a b D hs * x1P L a b D hs = 0 := by ring
          rw [this, map_zero, map_zero]
  rcases mul_eq_zero.mp hquad with h | h
  · left
    apply Subtype.ext
    rw [← hu₁, ← hu₂]
    congr 1; apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (δP L a b D hs))
    apply Ideal.Quotient.ringHom_ext
    ext v
    · have hc := hagree_Pbar ⟨Ideal.Quotient.mk _ (MvPolynomial.C v), by
        change σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.C v)) = _
        simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]⟩
      simpa using hc.symm
    · rcases v with ℓ | i
      · have hℓ := hagree_Pbar (qBarRingHom L a b D hs (MvPolynomial.X ℓ))
        simpa [qBarRingHom, baseToQuot] using hℓ.symm
      · fin_cases i
        · exact sub_eq_zero.mp h
        · have hx0eq : b₀ = a₀ := sub_eq_zero.mp h
          have hx1eq : φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs)) = a₁ := by
            rw [map_add, map_add] at he1
            change a₀ + a₁ = b₀ + φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs)) at he1
            rw [hx0eq] at he1
            exact (add_left_cancel he1).symm
          exact hx1eq
  · right
    rw [← hu₁, ← hu₂, σU_gwx, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (δP L a b D hs))
    apply Ideal.Quotient.ringHom_ext
    ext v
    · have hc := hagree_Pbar ⟨Ideal.Quotient.mk _ (MvPolynomial.C v), by
        change σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.C v)) = _
        simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]⟩
      simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        σURingHom, IsLocalization.Away.lift_eq]
      have hfix : σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.C v)) =
          Ideal.Quotient.mk _ (MvPolynomial.C v) := by
        simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]
      rw [hfix]
      exact hc.symm
    · rcases v with ℓ | i
      · have hℓ := hagree_Pbar (qBarRingHom L a b D hs (MvPolynomial.X ℓ))
        simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
          σURingHom, IsLocalization.Away.lift_eq]
        have hfix : σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ))) =
            Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ)) := by
          simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]
        rw [hfix]
        simpa [qBarRingHom, baseToQuot] using hℓ.symm
      · fin_cases i
        · simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
            σURingHom, IsLocalization.Away.lift_eq]
          change b₀ = φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (σPRingHom L a b D hs (x0P L a b D hs)))
          rw [σPRingHom_x0P]
          exact sub_eq_zero.mp h
        · simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
            σURingHom, IsLocalization.Away.lift_eq]
          change φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs)) =
            φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (σPRingHom L a b D hs (x1P L a b D hs)))
          rw [σPRingHom_x1P]
          have hx0eq : b₀ = a₁ := sub_eq_zero.mp h
          rw [map_add, map_add] at he1
          change a₀ + a₁ = b₀ + φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs)) at he1
          rw [hx0eq, add_comm a₀ a₁] at he1
          exact (add_left_cancel he1).symm





open scoped Etale MonoidalCategory


variable {Λ : Type (u + 1)} [CommRing Λ]




def realGWXUnorderedD1 (h2 : (2 : Λ) = 0) :
    (p_gwx (k := k) L a b D hs)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _) ⟶
      (qbar_gwx (k := k) L a b D hs)_*[ModuleCat.{u + 1} Λ].obj
        ((jI_gwx (k := k) L a b D hs)_!open[ModuleCat.{u + 1} Λ].obj (𝟙_ _)) :=
  unorderedD1 (Λ := Λ)
    (p_gwx L a b D hs) (q_gwx L a b D hs) (π1_gwx L a b D hs) (π2_gwx L a b D hs) (Δ_gwx L a b D hs)
    (jU_gwx L a b D hs) (ϖ_gwx L a b D hs) (ϖbar_gwx L a b D hs) (jI_gwx L a b D hs) (qbar_gwx L a b D hs)
    (isPullback_gwx L a b D hs)
    (by
      rw [ϖbar_gwx, qbar_gwx, q_gwx, ← Spec.map_comp]; congr 1)
    (σU_gwx L a b D hs)
    (by
      rw [σU_gwx, ϖ_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact σURingHom_comp_ϖRingHom L a b D hs)
    (σP_gwx L a b D hs)
    (by
      rw [σP_gwx, ϖbar_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext r; exact r.2)
    (by
      rw [σU_gwx, jU_gwx, σP_gwx, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      simp [σURingHom])
    (by
      rw [π1_gwx, p_gwx, q_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact reindexQuotRingHom_comp_base L a b D hs _)
    (by
      rw [π2_gwx, p_gwx, q_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact reindexQuotRingHom_comp_base L a b D hs _)
    (by
      rw [σP_gwx, π1_gwx, π2_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact σPRingHom_comp_π₁ L a b D hs)
    (by
      rw [σP_gwx, π2_gwx, π1_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact σPRingHom_comp_π₂ L a b D hs)
    (by
      rw [Δ_gwx, π1_gwx, ← Spec.map_comp, ← Spec.map_id]
      congr 1; apply CommRingCat.hom_ext; exact ΔRingHom_comp_π₁ L a b D hs)
    (by
      rw [Δ_gwx, π2_gwx, ← Spec.map_comp, ← Spec.map_id]
      congr 1; apply CommRingCat.hom_ext; exact ΔRingHom_comp_π₂ L a b D hs)
    (disjoint_jU_Δ_gwx L a b D hs)
    (lift_outside_jU_gwx L a b D hs)
    (nonempty_fiber_ϖ_gwx L a b D hs)
    (trans_fiber_ϖ_gwx L a b D hs)
    h2





theorem realGWXUnorderedD1_comp_pullback_counit (h2 : (2 : Λ) = 0) :
    let A := ModuleCat.{u + 1} Λ
    let e_jU := (Functor.Monoidal.εIso (jU_gwx L a b D hs)^*[A])
    realGWXUnorderedD1 (k := k) (Λ := Λ) L a b D hs h2 ≫
      (qbar_gwx L a b D hs)_*[A].map ((jI_gwx L a b D hs)_!open[A].map (Functor.LaxMonoidal.ε (ϖ_gwx L a b D hs)_*[A])) ≫
      (qbar_gwx L a b D hs)_*[A].map ((Etale.finiteOpenComparison A (isPullback_gwx L a b D hs)).app (𝟙_ _)) ≫
      (Etale.lowerStarComp A (ϖbar_gwx L a b D hs) (qbar_gwx L a b D hs) (q_gwx L a b D hs)
        (show q_gwx L a b D hs = ϖbar_gwx L a b D hs ≫ qbar_gwx L a b D hs from by
          rw [ϖbar_gwx, qbar_gwx, q_gwx, ← Spec.map_comp]; congr 1)).hom.app
        ((jU_gwx L a b D hs)_!open[A].obj (𝟙_ _)) ≫
      (q_gwx L a b D hs)_*[A].map ((jU_gwx L a b D hs)_!open[A].map e_jU.hom) ≫
      (q_gwx L a b D hs)_*[A].map
        ((Etale.openImmersionLowerShriekUpperStarAdjunction A (jU_gwx L a b D hs)).counit.app (𝟙_ _)) =
      orderedD1 (Λ := Λ) (p_gwx L a b D hs) (q_gwx L a b D hs) (π1_gwx L a b D hs) (π2_gwx L a b D hs)
        (by
          rw [π1_gwx, p_gwx, q_gwx, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; exact reindexQuotRingHom_comp_base L a b D hs _)
        (by
          rw [π2_gwx, p_gwx, q_gwx, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; exact reindexQuotRingHom_comp_base L a b D hs _) :=
  unorderedD1_comp_pullback_counit (Λ := Λ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2


end RealGWXObject


end


end GouGWXOnePointRealD1
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_GWXOnePointRealJ
section
section



open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Polynomial MvPolynomial
open GouGWXOnePointRealD1

namespace GouGWXOnePointRealJ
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
variable (L : ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)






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

end GeneralJ

section BaseBadRoots
variable {k : Type u} [Field k]
variable (L : ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)


def WpolyBase : (CoordX0 k L)[X] :=
  ∑ ℓ : Fin L, Polynomial.monomial ℓ.1 (MvPolynomial.X ℓ)



def FpolyBase (i : Fin s) : (CoordX0 k L)[X] :=
  (a i).map (MvPolynomial.C : k →+* CoordX0 k L) * WpolyBase (k := k) L +
    (b i).map (MvPolynomial.C : k →+* CoordX0 k L)

lemma monic_scale_FpolyBase (i : Fin s)
    (hb : b i ≠ 0) (hdeg : a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree) :
    (Polynomial.C (MvPolynomial.C (b i).leadingCoeff⁻¹ : CoordX0 k L) *
      FpolyBase (k := k) L a b i).Monic := by
  let emb : k →+* CoordX0 k L := MvPolynomial.C
  have hemb : Function.Injective emb := MvPolynomial.C_injective (Fin L) k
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
      have hLpos : 0 < L := by
        by_contra hL0
        have : L = 0 := by omega
        subst this
        exact hW0 (by simp [WpolyBase])
      have hdegW : (WpolyBase (k := k) L).natDegree < L := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hW0]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (L : WithBot ℕ) from WithBot.bot_lt_coe L)).mpr ?_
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
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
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

def IsBadRoot {Ω : Type u} [Field Ω] (φY : CoordX0 k L →+* Ω) (r : Ω) : Prop :=
  (∃ i : Fin s,
    ((FpolyBase (k := k) L a b i).map φY).eval r = 0 ∧
    ((FpolyBase (k := k) L a b i).map φY).derivative.eval r = 0) ∨
  ((D.map (φY.comp MvPolynomial.C)).eval r = 0 ∧
    ((FpolyBase (k := k) L a b ⟨0, hs⟩).map φY).eval r = 0)




def badRootsFinset {Ω : Type u} [Field Ω] [DecidableEq Ω] (φY : CoordX0 k L →+* Ω) : Finset Ω :=
  by
    classical
    exact ((annihilatingMonicPoly (k := k) L a b D).map φY).roots.toFinset.filter
      (IsBadRoot (k := k) L a b D hs φY)


lemma mem_badRootsFinset {Ω : Type u} [Field Ω] [DecidableEq Ω] (φY : CoordX0 k L →+* Ω)
    (hb : ∀ i : Fin s, b i ≠ 0)
    (hdeg : ∀ i : Fin s, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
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


end BaseBadRoots
end
end GouGWXOnePointRealJ

end
end
