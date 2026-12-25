import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M07bXLSeed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.LinearAlgebra.Lagrange

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.ShaFiniteness.Pad.Transport
  - OAI.NumberTheory.ShaFiniteness.Pad.API
  - OAI.NumberTheory.ShaFiniteness.Pad.North
  - OAI.NumberTheory.ShaFiniteness.Pad.Orbit
  - OAI.NumberTheory.ShaFiniteness.Pad.Radius
  - OAI.NumberTheory.ShaFiniteness.Pad.Expansion
  - OAI.NumberTheory.ShaFiniteness.Pad.Contact

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! ## Source: OAI.NumberTheory.ShaFiniteness.Pad.Transport -/

/-!
# Transporting extensions of finite places
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.RC Polynomial IntermediateField

variable {p : Nat.Primes}

lemma exists_coe_padicAlgCl_aux {q : ℕ} [Fact q.Prime] {x : PadicComplex q}
    (hx : IsAlgebraic ℚ_[q] x) :
    ∃ z : PadicAlgCl q, algebraMap _ _ z = x := by
  have h : x ∈ algebraicClosure (PadicAlgCl q) (PadicComplex q) :=
    mem_algebraicClosure_iff.mpr (hx.tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure _ _)] at h
  exact h

lemma exists_coe_padicAlgCl [Fact p.val.Prime] {x : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) :
    ∃ z : PadicAlgCl p.val, algebraMap _ _ z = x :=
  exists_coe_padicAlgCl_aux hx

open UniformSpace in
lemma cp_isometry_aux {q : ℕ} [Fact q.Prime] {x y : PadicComplex q}
    (hx : IsAlgebraic ℚ_[q] x) (h : IsConjRoot ℚ_[q] x y) :
    ∃ f : PadicComplex q ≃+* PadicComplex q, Isometry f ∧ f x = y := by
  have hy := (h.isIntegral_iff.mp hx.isIntegral).isAlgebraic
  obtain ⟨x, rfl⟩ := exists_coe_padicAlgCl_aux hx
  obtain ⟨y, rfl⟩ := exists_coe_padicAlgCl_aux hy
  have hx_int : IsIntegral ℚ_[q] x := Algebra.IsIntegral.isIntegral x
  have hy_int : IsIntegral ℚ_[q] y := Algebra.IsIntegral.isIntegral y
  have h' : IsConjRoot ℚ_[q] y x := by
    rw [isConjRoot_iff_aeval_eq_zero hy_int]
    have h0 : Polynomial.aeval (algebraMap (PadicAlgCl q) (PadicComplex q) x)
        (minpoly ℚ_[q] (algebraMap (PadicAlgCl q) (PadicComplex q) y)) = 0 :=
      (isConjRoot_iff_aeval_eq_zero (hy_int.map (IsScalarTower.toAlgHom ℚ_[q] _ _))).mp h.symm
    have hmin : minpoly ℚ_[q] (algebraMap (PadicAlgCl q) (PadicComplex q) y) = minpoly ℚ_[q] y :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ_[q] (PadicAlgCl q) (PadicComplex q))
        (algebraMap (PadicAlgCl q) (PadicComplex q)).injective y
    rw [hmin] at h0
    have hmap : (IsScalarTower.toAlgHom ℚ_[q] (PadicAlgCl q) (PadicComplex q))
        (Polynomial.aeval x (minpoly ℚ_[q] y)) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact h0
    exact (algebraMap (PadicAlgCl q) (PadicComplex q)).injective (hmap.trans (map_zero _).symm)
  obtain ⟨σ, rfl⟩ := h'.exists_algEquiv
  have iso (τ : Gal(PadicAlgCl q/ℚ_[q])) : Isometry τ :=
    AddMonoidHomClass.isometry_of_norm _ fun z => (spectralNorm_eq_of_equiv τ z).symm
  let f := Completion.mapRingEquiv σ.toRingEquiv (iso σ).continuous (iso σ.symm).continuous
  have hf : Isometry f := (iso σ).completion_map
  refine ⟨f, hf, Completion.map_coe (iso σ).uniformContinuous x⟩

lemma cp_isometry [Fact p.val.Prime] {x y : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) (h : IsConjRoot ℚ_[p.val] x y) :
    ∃ f : Cp p ≃+* Cp p, Isometry f ∧ f x = y :=
  cp_isometry_aux hx h

lemma cp_transport_aux {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [NumberField K]
    (v w : K →+* PadicComplex q) (h : ∀ x, ‖v x‖ = ‖w x‖) :
    ∃ f : PadicComplex q ≃+* PadicComplex q, Isometry f ∧ ∀ x, f (v x) = w x := by
  let G := (v.prod w).range
  let S := G.topologicalClosure
  have norm_eq {z : PadicComplex q × PadicComplex q} (hz : z ∈ S) : ‖z.1‖ = ‖z.2‖ :=
    closure_minimal (by rintro _ ⟨x, rfl⟩; exact h x)
      (isClosed_eq continuous_fst.norm continuous_snd.norm) hz
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x := v pb.gen
  let y := w pb.gen
  have hm (P : ℚ_[q][X]) : (aeval x P, aeval y P) ∈ S := by
    induction P using Polynomial.induction_on with
    | add P Q u t =>
      have h1 : (aeval x (P + Q), aeval y (P + Q)) = (aeval x P, aeval y P) + (aeval x Q, aeval y Q) :=
        Prod.ext (map_add _ _ _) (map_add _ _ _)
      rw [h1]
      exact S.add_mem u t
    | monomial n a ha =>
      have h1 : (aeval x (C a * X ^ (n + 1)), aeval y (C a * X ^ (n + 1))) =
          (aeval x (C a * X ^ n), aeval y (C a * X ^ n)) * (x, y) := by
        apply Prod.ext
        · change aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x
          simp only [map_mul, aeval_C, map_pow, aeval_X, pow_succ, mul_assoc]
        · change aeval y (C a * X ^ (n + 1)) = aeval y (C a * X ^ n) * y
          simp only [map_mul, aeval_C, map_pow, aeval_X, pow_succ, mul_assoc]
      rw [h1]
      exact S.mul_mem ha (G.le_topologicalClosure ⟨pb.gen, rfl⟩)
    | C a =>
      have hC : ∀ a : ℚ_[q], (algebraMap ℚ_[q] (PadicComplex q) a,
          algebraMap ℚ_[q] (PadicComplex q) a) ∈ S := fun a =>
        (Padic.denseRange_ratCast _).induction_on a
          (isClosed_closure.preimage ((continuous_algebraMap _ _).prodMk
            (continuous_algebraMap _ _)))
          (fun r => G.le_topologicalClosure ⟨r, Prod.ext (by simp) (by simp)⟩)
      simpa only [aeval_C] using hC a
  have hx : IsAlgebraic ℚ_[q] x :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) pb.gen).map
      v.toRatAlgHom).isAlgebraic.tower_top _
  have hxy : IsConjRoot ℚ_[q] x y := by
    rw [isConjRoot_iff_aeval_eq_zero hx.isIntegral, ← norm_eq_zero]
    exact (norm_eq (hm (minpoly ℚ_[q] x))).symm.trans (by simp [minpoly.aeval])
  obtain ⟨f, hf, e⟩ := cp_isometry_aux hx hxy
  refine ⟨f, hf, DFunLike.congr_fun (show (f.toRingHom.comp v).toRatAlgHom =
    w.toRatAlgHom from pb.algHom_ext e)⟩

/-- The isometry type of an algebraic number determines its conjugacy
class over the local field. -/
lemma cp_transport {K : Type} [Field K] [NumberField K]
    (v w : FinEmb K p)
    (h : letI : Fact p.val.Prime := ⟨p.property⟩; ∀ x, ‖v x‖ = ‖w x‖) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ f : Cp p ≃+* Cp p, Isometry f ∧ ∀ x, f (v x) = w x := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact cp_transport_aux v w h

lemma Pad.absTransport (K : Amb) [NumberField K] (e e' : Pad p)
    (h : letI : Fact p.val.Prime := ⟨p.property⟩; ∀ x ∈ K, ‖e x‖ = ‖e' x‖) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ g : AutC, Fixes g K ∧ ∀ z, ‖e' (g z)‖ = ‖e z‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨f,hf,h⟩ := cp_transport (padRes K e) (padRes K e') (fun x => h _ x.property)
  refine ⟨(e.trans f).trans e'.symm, fun x hx => ?_, fun z => ?_⟩
  · exact e'.injective ((e'.apply_symm_apply _).trans (h ⟨x,hx⟩))
  · change ‖e' (e'.symm (f (e z)))‖ = _
    rw [e'.apply_symm_apply, hf.norm_map_of_map_zero (map_zero _)]

lemma apply_padMap [Fact p.val.Prime] (e : Pad p) (x : ℚ_[p.val]) : e (padMap e x) = algebraMap _ _ x :=
  e.apply_symm_apply _

lemma padMap_mem [Fact p.val.Prime] (e : Pad p) (x : ℚ_[p.val]) : padMap e x ∈ padQ e := ⟨x,rfl⟩

lemma fixes_padQ [Fact p.val.Prime] {e : Pad p} {g : AutC} :
    Fixes g (padQ e) ↔ ∀ x, g (padMap e x) = padMap e x :=
  ⟨fun h x => h _ (padMap_mem _ _), by rintro h _ ⟨x,rfl⟩; exact h x⟩

lemma padMap_eq_aux {q : ℕ} [Fact q.Prime] (g : PadicComplex q ≃+* PadicComplex q)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (x : ℚ_[q]) :
    g (algebraMap ℚ_[q] (PadicComplex q) x) = algebraMap ℚ_[q] (PadicComplex q) x := by
  have hc : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  have hcl : IsClosed {z : ℚ_[q] | g (algebraMap ℚ_[q] (PadicComplex q) z) = algebraMap ℚ_[q] (PadicComplex q) z} :=
    isClosed_eq (hc.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)
  exact (Padic.denseRange_ratCast _).induction_on x hcl (fun r => by rw [map_ratCast, map_ratCast])

lemma padMap_eq [Fact p.val.Prime] {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : padMap e = padMap e' := by
  ext x
  apply e'.injective
  rw [apply_padMap]
  change (e.symm.trans e') (algebraMap ℚ_[p.val] (Cp p) x) = algebraMap ℚ_[p.val] (Cp p) x
  exact padMap_eq_aux (e.symm.trans e') (fun z =>
    (h (e.symm z)).symm.trans (congrArg norm (e.apply_symm_apply z))) x

lemma padQ_eq [Fact p.val.Prime] {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : padQ e = padQ e' := by
  unfold padQ
  rw [padMap_eq h]

lemma Pad.fixes_of_norm_eq [Fact p.val.Prime] {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) :
    Fixes (e.trans e'.symm) (padQ e) := by
  rw [fixes_padQ]
  intro x
  change e'.symm (e _) = _
  rw [apply_padMap, padMap_eq h]
  rfl

/-- Algebraic over the local field. -/
def padAlg (e : Pad p) : Amb :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ((algebraicClosure ℚ_[p.val] (Cp p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom

lemma mem_padAlg [Fact p.val.Prime] {e : Pad p} {x : ℂ} :
    x ∈ padAlg e ↔ IsAlgebraic ℚ_[p.val] (e x) :=
  mem_algebraicClosure_iff

lemma padQ_le (e : Pad p) : padQ e ≤ padAlg e := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rintro _ ⟨x, rfl⟩
  change padMap e x ∈ padAlg e
  rw [mem_padAlg, apply_padMap]
  exact (isIntegral_algebraMap (x := x)).isAlgebraic

lemma alg_le_padAlg (e : Pad p) : alg ≤ padAlg e := by
  have : Fact p.val.Prime := ⟨p.property⟩
  intro x hx
  rw [mem_padAlg]
  obtain ⟨f, hf, hev⟩ := (mem_algebraicClosure_iff.mp hx).isIntegral
  refine IsIntegral.isAlgebraic ⟨f.map (algebraMap ℚ ℚ_[p.val]),
    hf.map (algebraMap ℚ ℚ_[p.val]), ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap ℚ_[p.val] (Cp p)).comp (algebraMap ℚ ℚ_[p.val]) =
      e.toRingHom.comp (algebraMap ℚ ℂ) := by
    ext r; simp
  rw [hcomp]
  have h2 := Polynomial.hom_eval₂ f (algebraMap ℚ ℂ) e.toRingHom x
  have h3 : f.eval₂ (e.toRingHom.comp (algebraMap ℚ ℂ)) (e x) =
      e (f.eval₂ (algebraMap ℚ ℂ) x) := h2.symm
  rw [h3, hev, map_zero]

lemma cp_conj_of_algEquiv_aux {q : ℕ} [Fact q.Prime]
    (h : PadicComplex q ≃+* PadicComplex q)
    (hh : ∀ y : ℚ_[q], h (algebraMap ℚ_[q] (PadicComplex q) y) = algebraMap ℚ_[q] (PadicComplex q) y)
    (x : PadicComplex q) :
    IsConjRoot ℚ_[q] x (h x) := by
  let σ : Gal(PadicComplex q / ℚ_[q]) := { h with commutes' := hh }
  exact isConjRoot_of_algEquiv x σ

lemma fixes_padQ_cp_conj [Fact p.val.Prime] {e : Pad p} {g : AutC} (hg : Fixes g (padQ e)) (x : ℂ) :
    IsConjRoot ℚ_[p.val] (e x) (e (g x)) := by
  have heq : (e.symm.trans (g.trans e)) (e x) = e (g x) :=
    congrArg (fun z => e (g z)) (e.symm_apply_apply _)
  rw [← heq]
  refine cp_conj_of_algEquiv_aux (e.symm.trans (g.trans e)) (fun y => ?_) (e x)
  change e (g (e.symm (algebraMap _ _ y))) = algebraMap _ _ y
  have h1 : e.symm (algebraMap _ _ y) = padMap e y := rfl
  rw [h1, fixes_padQ.mp hg, apply_padMap]

lemma fixes_padQ_map_mem_padAlg [Fact p.val.Prime] {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    {x} (hx : x ∈ padAlg e) : g x ∈ padAlg e :=
  mem_padAlg.mpr ((fixes_padQ_cp_conj hg x).isIntegral_iff.mp
    (mem_padAlg.mp hx).isIntegral).isAlgebraic

lemma fixes_padQ_pad_norm [Fact p.val.Prime] {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    {x} (hx : x ∈ padAlg e) : ‖e (g x)‖ = ‖e x‖ := by
  obtain ⟨f,hf,h⟩ := cp_isometry (mem_padAlg.mp hx) (fixes_padQ_cp_conj hg x)
  rw [← h]
  exact hf.norm_map_of_map_zero (map_zero f) _

end Conjectures.Bsd.ShaAvBridgeV1.SF


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Pad.API -/

/-!
# Ramification toolkit: interface

We need local control, including for non-normal fields. `localDiff K e` is
a normalized log different per place; `diffLog K p` is its average over
embeddings; `rdLog K` sums the latter over primes p.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.RC Real Module IntermediateField

variable {K L : Amb} {p : Nat.Primes}

/-- The field generated by ℚp and prime-to-p roots of unity. -/
def ur (e : Pad p) : Amb :=
  padQ e ⊔ adjoin ℚ {x | ∃ m : ℕ, ¬ p.val ∣ m ∧ x ^ m = 1}

/-- Absolute inertia. -/
def inertia (e : Pad p) : Subgroup AutC :=
  fixer (ur e)

lemma fixes_padQ_of_inertia {e : Pad p} {g : AutC} (h : g ∈ inertia e) :
    Fixes g (padQ e) :=
  Fixes.mono (show Fixes g (ur e) from h) le_sup_left

/-- Interface of ramification results needed for the switching step. -/
class Pads : Prop where
  uniformizer (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) :
    ∃ x : K, 0 < ‖e x‖ ∧ ‖e x‖ < 1 ∧ ∀ y : K, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖
  residue {p : Nat.Primes} {e : Pad p} {g : AutC} (h : g ∈ inertia e)
      {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1
  localDiff_nonneg (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : 0 ≤ localDiff K e
  localDiff_le {K L : Amb} [NumberField K] [NumberField L] {p : Nat.Primes} {e : Pad p}
      (h : ∀ g ∈ inertia e, Fixes g K → Fixes g L) :
    localDiff L e ≤ localDiff K e
  localDiff_eq {K : Amb} [NumberField K] {p : Nat.Primes} {e : Pad p} :
    localDiff K e = 0 ↔ ∀ g ∈ inertia e, Fixes g K
  localDiff_sup (K L : Amb) [NumberField K] [NumberField L] {p : Nat.Primes} (e : Pad p) :
    localDiff (K ⊔ L) e ≤ localDiff K e + localDiff L e
  localDiff_extension {K L : Amb} [NumberField K] [NumberField L]
      {p : Nat.Primes} (e : Pad p) (h : K ≤ L)
      {d : ℕ} (hd : finrank ℚ L ≤ d * finrank ℚ K) :
    localDiff L e ≤ localDiff K e + log p.val + log d
  localDiff_map (K : Amb) [NumberField K] (g : AutC) {p : Nat.Primes} (e : Pad p) :
    localDiff (K.map g.toRingHom.toRatAlgHom) e = localDiff K (g.trans e)
  localDiff_galois (K : Amb) [NumberField K] [IsGalois ℚ K] {p : Nat.Primes} (e : Pad p) :
    localDiff K e = diffLog K p
  unram_iff {K : Amb} [NumberField K] {p : Nat.Primes} :
    Unram K p ↔ ∀ e : Pad p, localDiff K e = 0
  rdLog_sup (K L : Amb) [NumberField K] [NumberField L] :
    ShaAvCoarseV1.rdLog ↥(K ⊔ L) ≤ ShaAvCoarseV1.rdLog K + ShaAvCoarseV1.rdLog L
  rdLog_le {K L : Amb} [NumberField K] [NumberField L]
      (S : Finset Nat.Primes) (c : Nat.Primes → ℝ)
      (hin : ∀ p ∈ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e + c p)
      (hout : ∀ p ∉ S, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    ShaAvCoarseV1.rdLog L ≤ ShaAvCoarseV1.rdLog K + ∑ p ∈ S, c p
  rdLog_map (K : Amb) [NumberField K] (g : AutC) :
    ShaAvCoarseV1.rdLog (K.map g.toRingHom.toRatAlgHom) = ShaAvCoarseV1.rdLog K

namespace Pads
variable [Pads] [NumberField K] [NumberField L]

lemma localDiff_mono (h : L ≤ K) (e : Pad p) : localDiff L e ≤ localDiff K e :=
  Pads.localDiff_le fun _ _ hg => Fixes.mono hg h

lemma localDiff_local {e : Pad p} (h : L ≤ K ⊔ padQ e) : localDiff L e ≤ localDiff K e :=
  Pads.localDiff_le fun _ hI hg => Fixes.mono (Fixes.sup hg (fixes_padQ_of_inertia hI)) h

lemma unram_iff_inertia : Unram K p ↔ ∀ e : Pad p, ∀ g ∈ inertia e, Fixes g K := by
  simp only [Pads.unram_iff, Pads.localDiff_eq]

lemma unram_le (h : ∀ e : Pad p, localDiff L e ≤ localDiff K e) (hu : Unram K p) :
    Unram L p :=
  Pads.unram_iff.mpr fun e => ((h e).trans_eq (Pads.unram_iff.mp hu e)).antisymm (Pads.localDiff_nonneg _ _)

lemma unram_mono (h : L ≤ K) : Unram K p → Unram L p :=
  Pads.unram_le (Pads.localDiff_mono h)

lemma unram_sup (hK : Unram K p) (hL : Unram L p) : Unram ↥(K ⊔ L) p :=
  Pads.unram_iff_inertia.mpr fun e g hg =>
    Fixes.sup (Pads.unram_iff_inertia.mp hK e g hg) (Pads.unram_iff_inertia.mp hL e g hg)

lemma unram_map (g : AutC) (hK : Unram K p) : Unram (K.map g.toRingHom.toRatAlgHom) p :=
  Pads.unram_iff.mpr fun _ => (Pads.localDiff_map ..).trans (Pads.unram_iff.mp hK _)

lemma localDiff_bot (e : Pad p) : localDiff ⊥ e = 0 :=
  Pads.localDiff_eq.mpr fun _ _ => fixes_bot _

lemma localDiff_bound (K : Amb) [NumberField K] (e : Pad p) :
    localDiff K e ≤ log p.val + log (finrank ℚ K) := by
  simpa [localDiff_bot] using Pads.localDiff_extension e (bot_le (a := K))
    (d := finrank ℚ K) (Nat.le_mul_of_pos_right _ finrank_pos)

lemma rdLog_mono_of_localDiff (h : ∀ p, ∀ e : Pad p, localDiff L e ≤ localDiff K e) :
    ShaAvCoarseV1.rdLog L ≤ ShaAvCoarseV1.rdLog K := by
  simpa using Pads.rdLog_le ∅ 0 (by simp) (fun p _ => h p)

lemma rdLog_mono (h : L ≤ K) : ShaAvCoarseV1.rdLog L ≤ ShaAvCoarseV1.rdLog K :=
  Pads.rdLog_mono_of_localDiff fun _ => Pads.localDiff_mono h

end Pads
end Conjectures.Bsd.ShaAvBridgeV1.SF


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Pad.North -/

/-!
# XL bridge for ramification

Use Conjectures.Bsd.ShaAvBridgeV1.RC.XL.North to bring in the unramified norm bound, a
uniformizer theorem and a bound for the number of embeddings inducing
a fixed residue map.

The latter argument uses Spot's counting formula, residue cardinality
(`spot_exponent`) and Frobenius-translation trick (as in Spot's `wraps`);
we need an upper bound directly on a *residue* fiber rather than an
inertia orbit count.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Ram
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.RC NumberField IntermediateField

variable {p : Nat.Primes}

open XL.North
open scoped Conjectures.Bsd.ShaAvBridgeV1.RC.XL

private def qe (p : Nat.Primes) : QL p ≃ₐ[ℚ_[p.val]] PadicAlgCl p.val :=
  AlgEquiv.refl

private def j (p : Nat.Primes) : QL p →ₐ[ℚ_[p.val]] Cp p :=
  IsScalarTower.toAlgHom ℚ_[p.val] (PadicAlgCl p.val) (Cp p)

lemma j_norm (x : QL p) : ‖j p x‖ = ‖x‖ :=
  UniformSpace.Completion.norm_coe (x : PadicAlgCl p.val)

private lemma j_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) : ∃ y : QL p, j p y = e x := by
  obtain ⟨z, hz⟩ := exists_coe_padicAlgCl (mem_padAlg.mp hx)
  exact ⟨z, hz⟩

lemma ur_le (e : Pad p) : ur e ≤ padAlg e := by
  refine sup_le (padQ_le e) (adjoin_le_iff.mpr ?_)
  rintro x ⟨m,hm,hx⟩
  have h : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero _)
  exact alg_le_padAlg e (mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow h (by rw [hx]; exact isAlgebraic_one)))

lemma root_mem_ur (e : Pad p) {x : ℂ} {m : ℕ} (hm : ¬ p.val ∣ m)
    (hx : x ^ m = 1) : x ∈ ur e :=
  (show adjoin ℚ _ ≤ ur e from le_sup_right) (subset_adjoin _ _ ⟨m,hm,hx⟩)

lemma ur_bound {e : Pad p} {x : ℂ} (hx : x ∈ ur e) (hn : ‖e x‖ < 1) :
    ‖e x‖ ≤ (p.val : ℝ)⁻¹ := by
  let S : Amb := {
    carrier := {z : ℂ | ∃ y : QL p, (∀ g ∈ XL.North.inertia p, g y = y) ∧ j p y = e z}
    mul_mem' := fun ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩ =>
      ⟨y₁ * y₂, fun g hg => by rw [map_mul, h₁ g hg, h₂ g hg],
        by rw [map_mul, map_mul, e₁, e₂]⟩
    one_mem' := ⟨1, fun _ _ => map_one _, by rw [map_one, map_one]⟩
    zero_mem' := ⟨0, fun _ _ => map_zero _, by rw [map_zero, map_zero]⟩, add_mem' := fun ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩ =>
      ⟨y₁ + y₂, fun g hg => by rw [map_add, h₁ g hg, h₂ g hg],
        by rw [map_add, map_add, e₁, e₂]⟩
    algebraMap_mem' := fun r =>
      ⟨algebraMap ℚ (QL p) r,
        fun g _ => by
          have : (g.toRingHom.comp (algebraMap ℚ (QL p))) = algebraMap ℚ (QL p) :=
            Subsingleton.elim _ _
          exact DFunLike.congr_fun this r,
        by
          have : ((j p).toRingHom.comp (algebraMap ℚ (QL p))) =
              e.toRingHom.comp (algebraMap ℚ ℂ) :=
            Subsingleton.elim _ _
          exact DFunLike.congr_fun this r⟩
    inv_mem' := fun _ ⟨y, h, he⟩ =>
      ⟨y⁻¹, fun g hg => by rw [map_inv₀, h g hg], by rw [map_inv₀, map_inv₀, he]⟩
  }
  have h : ur e ≤ S := by
    refine sup_le ?_ (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨z, rfl⟩
      refine ⟨algebraMap ℚ_[p.val] (QL p) z, fun g _ => g.commutes z, ?_⟩
      change j p (algebraMap ℚ_[p.val] (QL p) z) = e (padMap e z)
      rw [(j p).commutes z, apply_padMap]
    rintro z ⟨m, hm, hz⟩
    obtain ⟨y, hy⟩ := j_lift (ur_le e (root_mem_ur _ hm hz))
    have hy' : y ^ m = 1 := (j p).injective (by
      change j p (y ^ m) = j p 1
      rw [map_pow, hy, ← map_pow, hz, map_one, map_one])
    exact ⟨y, fun g hg => inertia_root p hg hy' hm, hy⟩
  obtain ⟨y, hy, he⟩ := h hx
  rw [← he, j_norm] at hn ⊢
  exact (unram_bound hy hn).trans_eq (norm_p p)


lemma residue_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ∃ z ∈ ur e, ‖e (x - z)‖ < 1 := by
  rcases hi.lt_or_eq with hi'|hi'
  · exact ⟨0, zero_mem _, by simpa⟩
  obtain ⟨y,hy⟩ := j_lift hx
  rw [← hy, j_norm] at hi hi'
  have hy0 := (small_ne_zero p).mpr hi'
  obtain ⟨n,hn,h⟩ := residue_torsion p hy0
  obtain ⟨z,hz,hzn⟩ := lift_root p h hn
  refine ⟨e.symm (j p z), root_mem_ur e hn ?_, ?_⟩
  · rw [← map_pow, ← map_pow, hzn, map_one, map_one]
  rw [map_sub, e.apply_symm_apply, ← hy, ← map_sub, j_norm]
  exact (small_eq_iff p hi ((small_ne_zero p).mp (hz ▸ hy0)).le).mp hz.symm

lemma residue {e : Pad p} {g : AutC} (hg : g ∈ Conjectures.Bsd.ShaAvBridgeV1.SF.inertia e)
    {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1 := by
  obtain ⟨z,hz,h⟩ := residue_lift hx hi
  rw [show g x - x = g (x - z) - (x - z) by rw [map_sub, (show Fixes g _ from hg) z hz]; ring, map_sub]
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [fixes_padQ_pad_norm (fixes_padQ_of_inertia hg) (sub_mem hx (ur_le e hz)), norm_neg, max_self]
  exact h


open XL.Seed XL.North.Neck
variable {K : Type} [Field K] [NumberField K]

private def push (p : Nat.Primes) (a : Emb K) : FinEmb K p :=
  (j p).toRingHom.comp (here p a)


private lemma surj : Function.Surjective (push (K := K) p) := by
  letI : Fintype (FinEmb K p) := Embeddings.instFintypeRingHom K (Cp p)
  exact ((Fintype.bijective_iff_injective_and_card (push (K := K) p)).mpr
    ⟨fun _ _ h => Emb.ext fun x =>
      (via p).injective ((j p).injective (DFunLike.congr_fun h x)),
      (Emb.card K).trans (Embeddings.card K (Cp p)).symm⟩).2

open scoped Classical in
public def cluster (v : FinEmb K p) : Finset (FinEmb K p) :=
  Finset.univ.filter fun w => ∀ x : 𝓞 K, ‖w x - v x‖ < 1

lemma mem_cluster {v w : FinEmb K p} :
    w ∈ cluster v ↔ ∀ x : 𝓞 K, ‖w x - v x‖ < 1 := by
  simp [cluster]

private lemma cluster_bound (a : Emb K) :
    (cluster (push p a)).card ≤ (label p a).e := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let c := cluster (push p a)
  choose b hb using fun w : c => surj w.val
  have sb (w : c) : spot p (b w) = spot p a := by
    refine RingHom.ext fun x => ?_
    rw [spot_eq, spot_eq, small_eq_iff p (bound_here ..) (bound_here ..), ← j_norm, map_sub]
    change ‖push p (b w) _ - _‖ < 1
    rw [hb]
    exact mem_cluster.mp w.property x
  let v := label p a
  have lb (w : c) : label p (b w) = label p a := by
    ext; rw [label_ideal, label_ideal, sb]
  let s := {x : Emb K | label p x = v}
  let f (t : c × Fin v.f) : s :=
    ⟨loc p (φ ^ t.2.val) • b t.1, (label_smul ..).trans (lb _)⟩
  have hit (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ p.val ^ t.2.val := by
    dsimp only [f]
    rw [spot_smul, sb, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
  have hf : Function.Injective f := by
    rintro ⟨w,i⟩ ⟨z,k⟩ h
    obtain rfl : i = k := Fin.ext (spot_exponent p a i.isLt k.isLt fun x =>
      (hit (w,i) x).symm.trans (h.symm ▸ hit (z,k) x))
    have he : b w = b z := smul_left_cancel _ (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (by rw [← hb w, ← hb z, he])) rfl
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard, Nat.card_coe_set_eq] at hc
  rw [show s.ncard = _ from count p _ (prime_label p a)] at hc
  exact Nat.le_of_mul_le_mul_right hc v.f_pos

lemma exists_uniform_aux (v : FinEmb K p) :
    ∃ x : K, ∃ n ≥ (cluster v).card, ‖v x‖ ^ n = (p.val : ℝ)⁻¹ := by
  obtain ⟨a,rfl⟩ := surj v
  obtain ⟨x,h0,hx⟩ := V.exists_at (label p a) 1
  refine ⟨x,_,cluster_bound a,?_⟩
  change ‖j p (here p a x)‖ ^ _ = _
  rw [j_norm, norm_pow_p p a h0, show (label p a).ord x = 1 from hx, zpow_one, norm_p]

end Conjectures.Bsd.ShaAvBridgeV1.SF.Ram


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Pad.Orbit -/

/-!
# Absolute inertia orbits

We use the finite coset space of embeddings under absolute inertia.
-/

section

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Ram
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.RC NumberField IntermediateField

variable {p : Nat.Primes}

section
variable (K : Amb) (e : Pad p)

/-- Base change to the unramified field. -/
def loc : Amb := K ⊔ ur e

/-- Stabilizer on K. -/
def stab : Subgroup (inertia e) := (fixer K).subgroupOf _

/-- Orbit under inertia. -/
abbrev Orbit := inertia e ⧸ stab K e

def mk {e : Pad p} (g : inertia e) : Orbit K e := g

/-- Ramification index. -/
def idx : ℕ := (stab K e).index

end

variable {K L : Amb} {e : Pad p}


instance [NumberField K] : (stab K e).FiniteIndex := by
  have : (fixer K).FiniteIndex := ⟨by rw [index_fixer]; exact Module.finrank_pos.ne'⟩
  exact Subgroup.instFiniteIndex_subgroupOf _ _

scoped instance [NumberField K] : Fintype (Orbit K e) :=
  Fintype.ofFinite _

lemma le_loc : K ≤ loc K e := le_sup_left
lemma ur_le_loc : ur e ≤ loc K e := le_sup_right

lemma mem_loc {x : ℂ} :
    x ∈ loc K e ↔ ∀ g : inertia e, g ∈ stab K e → g.val x = x := by
  rw [mem_iff_fixed]
  exact ⟨fun h g hg => h _ (fixes_sup.mpr ⟨hg,g.property⟩),
    fun h g hg => h ⟨g,(fixes_sup.mp hg).2⟩ (fixes_sup.mp hg).1⟩

lemma loc_mono (h : K ≤ L) : loc K e ≤ loc L e :=
  sup_le_sup_right h _

lemma stab_anti (h : K ≤ L) : stab L e ≤ stab K e :=
  fun _ hg => fixer_le.mpr h hg

lemma mk_surjective : Function.Surjective (mk K (e := e)) :=
  QuotientGroup.mk_surjective

lemma mk_out (a : Orbit K e) : mk K a.out = a :=
  Quotient.out_eq a

scoped instance : One (Orbit K e) := ⟨mk K 1⟩

lemma mk_one : mk K (1 : inertia e) = 1 := rfl

lemma mk_eq {g h : inertia e} :
    mk K g = mk K h ↔ g⁻¹ * h ∈ stab K e :=
  QuotientGroup.eq

lemma mk_eq_one {g : inertia e} : mk K g = 1 ↔ g ∈ stab K e := by
  rw [eq_comm, ← mk_one, mk_eq, inv_one, one_mul]

lemma smul_mk (g h : inertia e) : g • mk K h = mk K (g * h) := rfl

def rep (a : Orbit K e) : AutC := a.out.val

lemma rep_mk (g : inertia e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (mk K g) x = g.val x := by
  have h := mem_loc.mp hx _ (mk_eq.mp (mk_out (mk K g)))
  exact (rep (mk K g)).eq_symm_apply.mp h.symm

lemma rep_one {x : ℂ} (hx : x ∈ loc K e) : rep (1 : Orbit K e) x = x :=
  rep_mk 1 hx

lemma rep_smul (g : inertia e) (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (g • a) x = g.val (rep a x) := by
  obtain ⟨h,rfl⟩ := mk_surjective a
  rw [smul_mk, rep_mk _ hx, rep_mk _ hx]; rfl

def emb (a : Orbit K e) : FinEmb K p :=
  padRes K ((rep a).trans e)

lemma emb_one : emb (1 : Orbit K e) = padRes K e :=
  RingHom.ext fun x => congrArg e (rep_one (le_loc x.property))

lemma emb_mk (g : inertia e) (x : K) :
    emb (mk K g) x = e (g.val x) :=
  congrArg e (rep_mk g (le_loc x.property))

lemma emb_injective : Function.Injective (emb (K := K) (e := e)) := by
  intro a b h
  rw [← mk_out a, ← mk_out b, mk_eq]
  change a.out.val⁻¹ * b.out.val ∈ fixer K
  exact mem_fixer_iff.mpr fun x hx => e.injective (DFunLike.congr_fun h ⟨x,hx⟩)


variable [NumberField K]

lemma card_orbit : Fintype.card (Orbit K e) = idx K e :=
  Nat.card_eq_fintype_card.symm

lemma idx_pos : 0 < idx K e := by
  rw [← card_orbit]; exact Fintype.card_pos

lemma loc_le : loc K e ≤ padAlg e :=
  sup_le ((le_alg K).trans (alg_le_padAlg e)) (ur_le e)

lemma rep_mem (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) : rep a x ∈ padAlg e := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact fixes_padQ_map_mem_padAlg (fixes_padQ_of_inertia a.out.property) (loc_le hx)

lemma rep_norm (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    ‖e (rep a x)‖ = ‖e x‖ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact fixes_padQ_pad_norm (fixes_padQ_of_inertia a.out.property) (loc_le hx)

lemma emb_mem (a : Orbit K e) : emb a ∈ cluster (padRes K e) := by
  refine mem_cluster.mpr fun x => ?_
  change ‖e (rep a x) - e x‖ < 1
  rw [← map_sub]
  exact residue a.out.property (loc_le (le_loc (x : K).property))
    (finEmb_norm_le_one (padRes K e) x)

end Conjectures.Bsd.ShaAvBridgeV1.SF.Ram


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Pad.Radius -/

/-!
# Uniformizers and inertia

We have a uniformizer candidate from XL with norm p^{-1/r},
where r is at least the size of the residue class. Taking a product
over absolute inertia conjugates gives the opposite inequality.
It also shows that absolute inertia indeed realizes all the
embeddings in a single residue class.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Ram
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.RC NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}

open Real

def rad (K : Amb) (e : Pad p) : ℝ := exp (-log p.val / idx K e)

lemma invp_pos (p : Nat.Primes) : 0 < (p.val : ℝ)⁻¹ :=
  inv_pos_of_pos (by exact_mod_cast p.property.pos)

omit [NumberField K] in
lemma rad_pos : 0 < rad K e := exp_pos _

lemma rad_lt : rad K e < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.property.one_lt)))
    (Nat.cast_pos.mpr idx_pos))

lemma rad_pow : rad K e ^ idx K e = (p.val : ℝ)⁻¹ := by
  rw [rad, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr idx_pos).ne', exp_neg,
    exp_log (by exact_mod_cast p.property.pos)]

open scoped Classical

private def images (K : Amb) [NumberField K] (e : Pad p) (x : ℂ) :=
  Finset.univ.image (fun a : Orbit K e => rep a x)


private lemma image_pow {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) :
    ‖e x‖ ^ (images K e x).card ≤ (p.val : ℝ)⁻¹ := by
  let s := images K e x
  have perm {g : AutC} (hg : g ∈ inertia e) {y} (hy : y ∈ s) : g y ∈ s := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rep_smul ⟨g,hg⟩ a hx⟩
  have hm : (∏ y ∈ s, y) ∈ ur e := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    rw [map_prod]
    refine Finset.prod_bijective g g.bijective
      (fun y => ⟨perm hg, fun hy => ?_⟩) (fun _ _ => rfl)
    exact g.symm_apply_apply y ▸ perm ((inertia e).inv_mem hg) hy
  have he : ‖e (∏ y ∈ s, y)‖ = ‖e x‖ ^ s.card := by
    rw [map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun y hy => ?_
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact rep_norm a hx
  have hs : 0 < s.card := by simp [s, images]
  exact he ▸ ur_bound hm (he.trans_lt (pow_lt_one₀ (norm_nonneg _) lt hs.ne'))


lemma le_rad {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) : ‖e x‖ ≤ rad K e := by
  apply le_of_pow_le_pow_left₀ (idx_pos (K := K) (e := e)).ne' rad_pos.le
  rw [rad_pow]
  refine le_trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le ?_) (image_pow hx lt)
  rw [← card_orbit, ← Finset.card_univ]
  exact Finset.card_image_le

structure Uniform (K : Amb) (e : Pad p) (x : ℂ) : Prop where
  mem : x ∈ loc K e
  norm : ‖e x‖ = rad K e

lemma Uniform.inj {x} (hx : Uniform K e x) :
    Function.Injective (fun a : Orbit K e => rep a x) := by
  have h := image_pow hx.mem (hx.norm.trans_lt rad_lt)
  rw [hx.norm, ← rad_pow (K := K) (e := e)] at h
  have hi := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp h
  rw [← card_orbit, ← Finset.card_univ] at hi
  simpa using Finset.card_image_iff.mp (hi.antisymm' Finset.card_image_le)

private lemma orbit_result (K : Amb) [NumberField K] (e : Pad p) :
    cluster (padRes K e) = Finset.univ.image (emb (K := K) (e := e)) ∧
      ∃ x : K, Uniform K e x := by
  obtain ⟨x,n,hn,hx⟩ := exists_uniform_aux (padRes K e)
  change ‖e x‖ ^ n = _ at hx
  let S := Finset.univ.image (emb (K := K) (e := e))
  have hc : S.card = idx K e := (Finset.card_image_of_injective _ emb_injective).trans
    (Finset.card_univ.trans card_orbit)
  have hs : S ⊆ cluster (padRes K e) := Finset.image_subset_iff.mpr fun a _ => emb_mem a
  have hm := le_loc (e := e) x.property
  have hl : ‖e x‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)).not_ge
      ((one_le_pow₀ h).trans_eq hx)
  have hu := le_rad hm hl
  have hn' : n ≤ idx K e := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp
    ((rad_pow (K := K) (e := e)).trans_le
      (hx.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hu _)))
  refine ⟨(Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hn.trans hn')).symm,
    x, hm, hu.antisymm (le_of_pow_le_pow_left₀
      (idx_pos (K := K) (e := e)).ne' (norm_nonneg _) ?_)⟩
  rw [rad_pow, ← hx, hn'.antisymm (by rw [← hc]; exact (Finset.card_le_card hs).trans hn)]


lemma exists_uniform (K : Amb) [NumberField K] (e : Pad p) : ∃ x : 𝓞 K, Uniform K e x := by
  obtain ⟨y,hy⟩ := (orbit_result K e).2
  let v := padRes K e
  obtain ⟨x,hx,_⟩ := weak_single v y (hy.norm.trans_le rad_lt.le)
    (fun _ => rad K e) (fun _ => rad_pos)
  exact ⟨x, le_loc (x : K).property, (cp_norm_eq_of_sub_lt
    ((hx v rfl).trans_eq hy.norm.symm)).trans hy.norm⟩

lemma cluster_iff {w : FinEmb K p} :
    w ∈ cluster (padRes K e) ↔ ∃ a : Orbit K e, emb a = w := by
  simp [(orbit_result K e).1]

end Conjectures.Bsd.ShaAvBridgeV1.SF.Ram


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Pad.Expansion -/

/-!
# Expansion in a local uniformizer
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Ram
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.RC NumberField IntermediateField

variable {p : Nat.Primes} {e : Pad p}

open Polynomial


lemma cp_sum_dominant {ι : Type*} {s : Finset ι} {f : ι → Cp p}
    {i : ι} (hi : i ∈ s) (pos : 0 < ‖f i‖)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  apply cp_norm_eq_of_sub_lt
  rw [← Finset.sum_erase_eq_sub hi]
  rcases (s.erase i).eq_empty_or_nonempty with h0|hne
  · simpa [h0] using pos
  obtain ⟨j,hj,hj'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
  exact hj'.trans_lt (h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))

/-- If the powers have values distinct modulo the value group of N,
the evaluation norm is at least the norm of every term. -/
lemma term_le (N : Amb) {x : ℂ} (pos : 0 < ‖e x‖) (lt : ‖e x‖ < 1) {d : ℕ}
    (gap : ∀ y ∈ N, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖ ^ d)
    {P : ℂ[X]} (hP : ∀ i, P.coeff i ∈ N) (hd : P.natDegree < d)
    {i : ℕ} (hi : i < d) :
    ‖e (P.coeff i)‖ * ‖e x‖ ^ i ≤ ‖e (P.eval x)‖ := by
  let f j := e (P.coeff j * x ^ j)
  have eh j : ‖f j‖ = ‖e (P.coeff j)‖ * ‖e x‖ ^ j := by simp [f, norm_mul]
  have ne {j k : ℕ} (l : j < k) (hk : k < d) (pk : 0 < ‖f k‖) :
      ‖f j‖ ≠ ‖f k‖ := by
    intro eq
    have rat : ‖e (P.coeff j / P.coeff k)‖ = ‖e x‖ ^ (k - j) := by
      rw [eh] at pk
      rw [map_div₀, norm_div, div_eq_iff (left_ne_zero_of_mul pk.ne')]
      apply mul_right_cancel₀ (pow_pos pos j).ne'
      rw [← eh, eq, eh, mul_comm (_ ^ (k-j)), mul_assoc, ← pow_add, Nat.sub_add_cancel l.le]
    have h := gap _ (N.div_mem (hP j) (hP k))
      (rat.trans_lt (pow_lt_one₀ pos.le lt (by omega)))
    exact (pow_right_strictAnti₀ pos lt (by omega)).not_ge (rat.symm.trans_le h)
  rw [← eh, eval_eq_sum_range' hd, map_sum]
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.range d) (fun j => ‖f j‖)
    ⟨i, Finset.mem_range.mpr hi⟩
  refine (h i (Finset.mem_range.mpr hi)).trans ?_
  by_cases pk : 0 < ‖f k‖
  · refine (cp_sum_dominant hk pk fun j hj hn => (h j hj).lt_of_ne ?_).ge
    rcases hn.lt_or_gt with l|l
    · exact ne l (Finset.mem_range.mp hk) pk
    · exact fun e => ne l (Finset.mem_range.mp hj) (pk.trans_eq e.symm) e.symm
  exact (not_lt.mp pk).trans (norm_nonneg _)


variable {K : Amb} [NumberField K] {x : ℂ}

/-- Integral interpolation across the absolute inertia orbit. -/
lemma Uniform.expand (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ a : Orbit K e, P.eval (rep a x) = rep a y := by
  classical
  let s : Finset (Orbit K e) := Finset.univ
  let r (a : Orbit K e) := rep a y
  let P := Lagrange.interpolate s (fun a => rep a x) r
  have he (a : Orbit K e) : P.eval (rep a x) = rep a y :=
    Lagrange.eval_interpolate_at_node _ hx.inj.injOn (Finset.mem_univ a)
  have h0 := he 1
  rw [rep_one hx.mem, rep_one hy] at h0
  have hd : P.degree < s.card := Lagrange.degree_interpolate_lt _ hx.inj.injOn
  have hP i : P.coeff i ∈ ur e := by
    rw [mem_iff_fixed]
    intro g hg
    have h : P.map g.toRingHom = P := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hx.inj.injOn
        (degree_map_le.trans_lt hd) hd (fun a _ => ?_)
      let u : inertia e := ⟨g,hg⟩
      rw [he, ← smul_inv_smul u a, rep_smul _ _ hx.mem, rep_smul _ _ hy]
      change (P.map g.toRingHom).eval (g.toRingHom _) = _
      rw [eval_map_apply, he]
      rfl
    exact (coeff_map g.toRingHom i).symm.trans (congrArg (fun Q => Q.coeff i) h)

  have hdn : P.natDegree < idx K e := by
    by_cases hz : P = 0
    · simpa [hz] using (idx_pos (K := K) (e := e))
    rw [natDegree_lt_iff_degree_lt hz]
    simpa only [s, Finset.card_univ, card_orbit] using hd
  refine ⟨P, fun i => ?_, he⟩
  rcases lt_or_ge i (idx K e) with hil|hig
  · have pos := rad_pos.trans_eq hx.norm.symm
    have lt := hx.norm.trans_lt rad_lt
    have hb := term_le _ pos lt
      (fun _ hm hlt => (ur_bound hm hlt).trans_eq (by rw [hx.norm, rad_pow])) hP hdn hil
    rw [h0, hx.norm] at hb
    by_contra! hn
    have hi' : ‖e (P.coeff i)‖⁻¹ ≤ (p.val : ℝ)⁻¹ := by
      have hv : ‖e (P.coeff i)⁻¹‖ < 1 := by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hn
      simpa using ur_bound ((ur e).inv_mem (hP i)) hv
    have hr := pow_right_strictAnti₀ (rad_pos (K := K) (e := e)) rad_lt hil
    refine (hi'.trans_lt (rad_pow.symm.trans_lt hr)).not_ge ?_
    rw [← one_div, le_div_iff₀' (zero_lt_one.trans hn)]
    exact hb.trans hi
  · simp [coeff_eq_zero_of_natDegree_lt (hdn.trans_le hig)]


lemma cp_le {a b : cpInt p} (h : a ∣ b) : ‖(b : Cp p)‖ ≤ ‖(a : Cp p)‖ := by
  obtain ⟨z,rfl⟩ := h
  change ‖(a : Cp p) * z‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.property

def Uniform.node (hx : Uniform K e x) (a : Orbit K e) : cpInt p :=
  ⟨e (rep a x), (rep_norm a hx.mem).trans_le (hx.norm.trans_le rad_lt.le)⟩

lemma Uniform.node_injective (hx : Uniform K e x) : Function.Injective hx.node :=
  fun _ _ h => hx.inj (e.injective (congrArg Subtype.val h))

lemma Uniform.expand_cp (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : Polynomial (cpInt p),
      ∀ a, (↑(P.eval (hx.node a) : cpInt p) : Cp p) = e (rep a y) := by
  obtain ⟨P,hP,h⟩ := hx.expand hy hi
  let i := algebraMap (cpInt p) (Cp p)
  have hl : P.map e.toRingHom ∈ lifts i := (lifts_iff_coeff_lifts ..).mpr (fun j => by
    rw [coeff_map]; exact ⟨⟨_, hP j⟩, rfl⟩)
  obtain ⟨Q,hQ⟩ := (mem_lifts ..).mp hl
  refine ⟨Q,fun a => ?_⟩
  change i _ = _
  rw [← eval_map_apply, hQ]
  change (P.map _).eval (e.toRingHom _) = _
  rw [eval_map_apply, h]
  rfl


lemma Uniform.distance_le (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) (a b : Orbit K e) :
    ‖e (rep a y) - e (rep b y)‖ ≤ ‖e (rep a x) - e (rep b x)‖ := by
  obtain ⟨P,hP⟩ := hx.expand_cp hy hi
  rw [← hP, ← hP]
  exact cp_le (sub_dvd_eval_sub (hx.node a) (hx.node b) P)

end Conjectures.Bsd.ShaAvBridgeV1.SF.Ram


/-! ## Source: OAI.NumberTheory.ShaFiniteness.Pad.Contact -/

/-!
# Inertia contacts
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.SF.Ram
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.RC NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real

section
variable {v w : FinEmb K p}

section

def sep (v w : FinEmb K p) : ℝ :=
  ⨆ x : 𝓞 K, ‖v x - w x‖

lemma sep_symm (v w : FinEmb K p) : sep v w = sep w v :=
  iSup_congr fun _ => norm_sub_rev _ _

private lemma up (v w : FinEmb K p) (x : 𝓞 K) : ‖v x - w x‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le (finEmb_norm_le_one ..) (finEmb_norm_le_one ..)

lemma sep_le (v w : FinEmb K p) : sep v w ≤ 1 :=
  ciSup_le (up v w)

lemma le_sep (v w : FinEmb K p) (x : 𝓞 K) : ‖v x - w x‖ ≤ sep v w :=
  le_ciSup (f := fun x : 𝓞 K => ‖v x - w x‖) ⟨1, by rintro _ ⟨y,rfl⟩; exact up _ _ _⟩ x

lemma contact_eq (v w : FinEmb K p) : padContact v w = -log (sep v w) := by
  unfold padContact sep
  exact zero_sub _

lemma contact_self (v : FinEmb K p) : padContact v v = 0 := by
  simp [padContact]


lemma contact_nonneg (v w : FinEmb K p) : 0 ≤ padContact v w := by
  rw [contact_eq]
  exact neg_nonneg.mpr (log_nonpos ((norm_nonneg _).trans (le_sep v w 0)) (sep_le v w))

end

private lemma outside (h : w ∉ cluster v) : ∃ x : 𝓞 K, ‖v x - w x‖ = 1 := by
  rw [mem_cluster] at h
  push Not at h
  obtain ⟨x,h⟩ := h
  exact ⟨x, (norm_sub_rev ..).trans (h.antisymm' (up ..))⟩

lemma sep_one (h : w ∉ cluster v) : sep v w = 1 := by
  obtain ⟨x,h⟩ := outside h
  exact (sep_le ..).antisymm (h ▸ le_sep v w x)

end

variable {x : ℂ}

lemma Uniform.sep (hx : Uniform K e x) (a b : Orbit K e) :
    sep (emb a) (emb b) = ‖e (rep a x) - e (rep b x)‖ := by
  apply le_antisymm
  · exact ciSup_le fun y => hx.distance_le (le_loc (y : K).property)
      (finEmb_norm_le_one (padRes K e) y) a b
  · obtain ⟨y,hy⟩ := exists_uniform K e
    exact (hy.distance_le hx.mem (hx.norm.trans_le rad_lt.le) a b).trans (le_sep (emb a) (emb b) y)

lemma sep_orbit_pos {a b : Orbit K e} (h : a ≠ b) : 0 < sep (emb a) (emb b) := by
  obtain ⟨x,hx⟩ := exists_uniform K e
  rw [hx.sep, norm_pos_iff, sub_ne_zero]
  exact e.injective.ne (hx.inj.ne h)


lemma sep_pos {v w : FinEmb K p} (h : v ≠ w) : 0 < sep v w := by
  by_cases hw : w ∈ cluster v
  · obtain ⟨e,rfl⟩ := padRes_surjective K p v
    obtain ⟨b,rfl⟩ := cluster_iff.mp hw
    rw [← emb_one] at h ⊢
    exact sep_orbit_pos (ne_of_apply_ne _ h)
  · rw [sep_one hw]; exact zero_lt_one

lemma sep_attained (v w : FinEmb K p) : ∃ x : 𝓞 K, ‖v x - w x‖ = sep v w := by
  by_cases hw : w ∈ cluster v
  · obtain ⟨e,rfl⟩ := padRes_surjective K p v
    obtain ⟨b,rfl⟩ := cluster_iff.mp hw
    obtain ⟨x,hx⟩ := exists_uniform K e
    rw [← emb_one]
    exact ⟨x, (hx.sep 1 b).symm⟩
  · rw [sep_one hw]; exact outside hw

def cost (a : Orbit K e) : ℝ := padContact (padRes K e) (emb a)


lemma Uniform.cost (hx : Uniform K e x) (a : Orbit K e) :
    cost a = -log ‖e x - e (rep a x)‖ := by
  rw [Ram.cost, ← emb_one, contact_eq, hx.sep, rep_one hx.mem]

lemma cost_nonneg (a : Orbit K e) : 0 ≤ cost a := contact_nonneg _ _

lemma cost_one : cost (1 : Orbit K e) = 0 := by
  rw [cost, emb_one, contact_self]

lemma Uniform.sep_pos (hx : Uniform K e x) {a : Orbit K e} (h : a ≠ 1) :
    0 < ‖e x - e (rep a x)‖ := by
  have hp := sep_orbit_pos h.symm
  rwa [hx.sep, rep_one hx.mem] at hp

lemma cost_lb {a : Orbit K e} (h : a ≠ 1) : log p.val / idx K e ≤ cost a := by
  obtain ⟨x,hx⟩ := exists_uniform K e
  rw [hx.cost, le_neg, ← neg_div, ← log_exp (-log p.val / idx K e)]
  refine log_le_log (hx.sep_pos h) ?_
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg, rep_norm a hx.mem, hx.norm, max_self]
  exact le_rfl


lemma diff_eq (K : Amb) [NumberField K] (e : Pad p) :
    localDiff K e = ∑ a : Orbit K e, cost a := by
  rw [localDiff, localDiffAt, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective _ emb_injective _ _ (fun w hw => ?_) (fun _ => rfl)).symm
  rw [contact_eq, sep_one (fun h => hw (cluster_iff.mp h)), log_one, neg_zero]

lemma diff_nonneg (K : Amb) [NumberField K] (e : Pad p) : 0 ≤ localDiff K e := by
  rw [diff_eq]
  exact Finset.sum_nonneg fun _ _ => cost_nonneg _

lemma diff_zero_of (h : ∀ a : Orbit K e, a = 1) : localDiff K e = 0 := by
  rw [diff_eq]
  exact Finset.sum_eq_zero fun a _ => by rw [h a, cost_one]

lemma diff_lb (h : ∃ a : Orbit K e, a ≠ 1) : log p.val / 2 ≤ localDiff K e := by
  classical
  have h2 : 2 ≤ idx K e := by
    rw [← card_orbit]
    obtain ⟨a,ha⟩ := h
    have : Nontrivial (Orbit K e) := ⟨a,1,ha⟩
    exact Fintype.one_lt_card
  have hp := log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.property.one_lt)
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Orbit K e)), cost_one, zero_add]
  refine le_trans ?_ (Finset.sum_le_sum (fun a ha => cost_lb (Finset.ne_of_mem_erase ha)))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_orbit, Nat.cast_sub (by omega), Nat.cast_one, ← mul_div_assoc]

  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr idx_pos)]
  nlinarith [show (2 : ℝ) ≤ idx K e by exact_mod_cast h2]

lemma diff_zero_iff : localDiff K e = 0 ↔ ∀ g ∈ inertia e, Fixes g K := by
  constructor
  · intro h g hg
    suffices mk K (⟨g,hg⟩ : inertia e) = 1 from mk_eq_one.mp this
    by_contra ne
    have hp := log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.property.one_lt)
    have := diff_lb ⟨_,ne⟩
    linarith
  · intro h
    apply diff_zero_of
    intro a
    rw [← mk_out a, mk_eq_one]
    exact h _ a.out.property

end Conjectures.Bsd.ShaAvBridgeV1.SF.Ram

