import Mathlib
import Conjectures.CenterManuscripts.FieldRationalOpenCover

/- SPDX-License-Identifier: Apache-2.0 -/

/-!
Uniform projective-to-affine inverse forms for absolutely irreducible plane curves
over number fields.

Follows Section 6 of Taoyu Zhu, Hilbert Tenth Problem in Two Variables:
Number Fields and Finitely Generated Subrings (53bd725dcc).
Reuses verified Goldbach modules FieldRationalOpenCover, IntegralSplitExceptions,
FieldPowerCanonical, FieldAnisotropicMerge, and FieldSystemVerification.
-/

namespace FixedModelInverse

open MvPolynomial Computable RatCoverPoly
open FieldAnisotropicMergeAux (times scale timesC scaleC)
open FieldSysCommon (foldC mapC allC)

abbrev A := SplitCert.A
abbrev P := SplitCert.P
abbrev T := List (A × List ℕ)
abbrev Inp := A × P × List P
abbrev Out := P × T × T × T

-- Compact certificate layout with small product depth for fast Primcodable synthesis:
-- s.1     = (n, ex, ey) : ℕ × List ℤ × List ℤ
-- s.2.1   = gs : List T, where [g0, g1, g2]
-- s.2.2   = ps : List P, where [q0, q1, u0, v0, u1, v1]
abbrev Cert := (ℕ × List ℤ × List ℤ) × (List T × List P)

def termP (z : List P) (t : A × List ℕ) : P :=
  times [(t.1, 0, 0)] (t.2.foldr (fun i acc => times (z.getD i []) acc) oneP)

def substT (z : List P) (g : T) : P :=
  g.foldr (fun t acc => termP z t ++ acc) []

def sameB (n m : ℕ) (g : T) : Bool :=
  g.all (fun t => decide (t.2.length = n) && t.2.all (fun i => decide (i < m)))

def checkCert (z : A × P → Bool) (inp : Inp) (s : Cert) : Bool :=
  let l := inp.1
  let p := inp.2.1
  let zs := inp.2.2
  let n := s.1.1
  let ex := s.1.2.1
  let ey := s.1.2.2
  let gs := s.2.1
  let ps := s.2.2
  let g0 := gs.getD 0 []
  let g1 := gs.getD 1 []
  let g2 := gs.getD 2 []
  let q0 := ps.getD 0 []
  let q1 := ps.getD 1 []
  let u0 := ps.getD 2 []
  let v0 := ps.getD 3 []
  let u1 := ps.getD 4 []
  let v1 := ps.getD 5 []
  let r1 := substT zs g2
  decide (0 < n) &&
  sameB n zs.length g0 &&
  sameB n zs.length g1 &&
  sameB n zs.length g2 &&
  RatCoverCert.eqZ z l (substT zs g0) (times varX r1 ++ times p q0) &&
  RatCoverCert.eqZ z l (substT zs g1) (times varY r1 ++ times p q1) &&
  RootC.nz ex &&
  RootC.nz ey &&
  RatCoverCert.eqZ z l (times u0 p ++ times v0 r1) (SplitBound.ux ex) &&
  RatCoverCert.eqZ z l (times u1 p ++ times v1 r1) (SplitBound.uy ey)

def buildOut (zs : List P) (gs : List T) : Out :=
  let g0 := gs.getD 0 []
  let g1 := gs.getD 1 []
  let g2 := gs.getD 2 []
  (substT zs g2, g0, g1, g2)

section Computability

lemma termPC : Computable₂ termP := by
  let U := List P × (A × List ℕ)
  have cconst : Computable (fun u : U => [(u.2.1, 0, 0)]) :=
    list_cons.comp ((fst.comp snd).pair (const ((0 : ℕ), (0 : ℕ)))) (const ([] : P))
  have cstep : Computable₂ (fun (u : U) (p : ℕ × P) => times (u.1.getD p.1 []) p.2) :=
    (timesC.comp
      ((Primrec.list_getD ([] : P)).to_comp.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  have cprod : Computable (fun u : U => u.2.2.foldr (fun i acc => times (u.1.getD i []) acc) oneP) :=
    foldC (snd.comp snd) (const oneP) cstep
  exact (timesC.comp cconst cprod).to₂

lemma substTC : Computable₂ substT := by
  let U := List P × T
  have cstep : Computable₂ (fun (u : U) (p : (A × List ℕ) × P) => termP u.1 p.1 ++ p.2) :=
    (list_append.comp (termPC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const ([] : P)) cstep).to₂

private lemma andC {D : Type} [Primcodable D] {a b : D → Bool}
    (ca : Computable a) (cb : Computable b) : Computable (fun d => a d && b d) :=
  Primrec.and.to_comp.comp ca cb

private lemma eqZC {D : Type} [Primcodable D] {z : A × P → Bool} (cz : Computable z)
    {l : D → A} {p q : D → P} (cl : Computable l) (cp : Computable p) (cq : Computable q) :
    Computable (fun d => RatCoverCert.eqZ z (l d) (p d) (q d)) :=
  cz.comp (cl.pair (subPC.comp cp cq))

lemma sameBC {D : Type} [Primcodable D] {n m : D → ℕ} {g : D → T}
    (cn : Computable n) (cm : Computable m) (cg : Computable g) :
    Computable (fun d => sameB (n d) (m d) (g d)) := by
  have hlt : Computable₂ (fun (a b : ℕ) => decide (a < b)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp.to₂
  have heq : Computable₂ (fun (a b : ℕ) => decide (a = b)) :=
    (PrimrecPred.decide (Primrec.eq (α := ℕ))).to_comp.to₂
  have hinner : Computable₂ (fun (p : D × (A × List ℕ)) (i : ℕ) => decide (i < m p.1)) :=
    (hlt.comp snd (cm.comp (fst.comp fst))).to₂
  have hall_i : Computable (fun p : D × (A × List ℕ) =>
      p.2.2.all (fun i => decide (i < m p.1))) :=
    allC (snd.comp snd) hinner
  have hlen : Computable (fun p : D × (A × List ℕ) => decide (p.2.2.length = n p.1)) :=
    heq.comp (list_length.comp (snd.comp snd)) (cn.comp fst)
  have hstep : Computable₂ (fun (d : D) (t : A × List ℕ) =>
      decide (t.2.length = n d) && t.2.all (fun i => decide (i < m d))) :=
    (andC hlen hall_i).to₂
  exact allC cg hstep

set_option maxHeartbeats 800000 in
lemma checkCertC {z : A × P → Bool} (cz : Computable z) : Computable₂ (checkCert z) := by
  let D := Inp × Cert
  have cl : Computable (fun d : D => d.1.1) := fst.comp fst
  have cp : Computable (fun d : D => d.1.2.1) := fst.comp (snd.comp fst)
  have czs : Computable (fun d : D => d.1.2.2) := snd.comp (snd.comp fst)
  have cn : Computable (fun d : D => d.2.1.1) := fst.comp (fst.comp snd)
  have cex : Computable (fun d : D => d.2.1.2.1) := fst.comp (snd.comp (fst.comp snd))
  have cey : Computable (fun d : D => d.2.1.2.2) := snd.comp (snd.comp (fst.comp snd))
  have cgs : Computable (fun d : D => d.2.2.1) := fst.comp (snd.comp snd)
  have cps : Computable (fun d : D => d.2.2.2) := snd.comp (snd.comp snd)
  have getG (k : ℕ) : Computable (fun d : D => d.2.2.1.getD k []) :=
    (Primrec.list_getD ([] : T)).to_comp.comp cgs (const k)
  have getP (k : ℕ) : Computable (fun d : D => d.2.2.2.getD k []) :=
    (Primrec.list_getD ([] : P)).to_comp.comp cps (const k)
  have cg0 := getG 0
  have cg1 := getG 1
  have cg2 := getG 2
  have cq0 := getP 0
  have cq1 := getP 1
  have cu0 := getP 2
  have cv0 := getP 3
  have cu1 := getP 4
  have cv1 := getP 5
  have cr1 := substTC.comp czs cg2
  have clen := list_length.comp czs
  have hlt : Computable₂ (fun (a b : ℕ) => decide (a < b)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp.to₂
  have c1 := hlt.comp (const 0) cn
  have c2 := sameBC cn clen cg0
  have c3 := sameBC cn clen cg1
  have c4 := sameBC cn clen cg2
  have c5 := eqZC cz cl (substTC.comp czs cg0)
    (list_append.comp (timesC.comp (const varX) cr1) (timesC.comp cp cq0))
  have c6 := eqZC cz cl (substTC.comp czs cg1)
    (list_append.comp (timesC.comp (const varY) cr1) (timesC.comp cp cq1))
  have c7 := RootC.nzP.to_comp.comp cex
  have c8 := RootC.nzP.to_comp.comp cey
  have c9 := eqZC cz cl
    (list_append.comp (timesC.comp cu0 cp) (timesC.comp cv0 cr1))
    (SplitBound.uxC.comp cex)
  have c10 := eqZC cz cl
    (list_append.comp (timesC.comp cu1 cp) (timesC.comp cv1 cr1))
    (SplitBound.uyC.comp cey)
  exact (andC (andC (andC (andC (andC (andC (andC (andC (andC
    c1 c2) c3) c4) c5) c6) c7) c8) c9) c10).to₂

lemma buildOutC : Computable₂ buildOut := by
  let D := List P × List T
  have getG (k : ℕ) : Computable (fun d : D => d.2.getD k []) :=
    (Primrec.list_getD ([] : T)).to_comp.comp snd (const k)
  have cg0 := getG 0
  have cg1 := getG 1
  have cg2 := getG 2
  exact ((substTC.comp fst cg2).pair (cg0.pair (cg1.pair cg2))).to₂

end Computability

section Algebra

noncomputable section

lemma sameB_iff (n m : ℕ) (g : T) :
    sameB n m g = true ↔ ∀ t ∈ g, t.2.length = n ∧ ∀ i ∈ t.2, i < m := by
  simp [sameB, List.all_eq_true]

lemma eqZ_iff {K : Type} [Field K] [NumberField K] (a : K)
    (z : A × P → Bool) (l : A)
    (test : ∀ p, z (l, p) = true ↔ SplitCert.H a p = 0) (p q : P) :
    RatCoverCert.eqZ z l p q = true ↔ SplitCert.H a p = SplitCert.H a q := by
  rw [RatCoverCert.eqZ, test, H_subP, sub_eq_zero]

lemma getD_map_aeval {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (a : K) (u : Fin 2 → L) (z : List P) (i : ℕ) :
    (z.map (fun q => MvPolynomial.aeval u (SplitCert.H a q))).getD i 0 =
      MvPolynomial.aeval u (SplitCert.H a (z.getD i [])) := by
  by_cases hi : i < z.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hge : z.length ≤ i := Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, SplitCert.H]

lemma H_fold_prod {K : Type} [Field K] [NumberField K] (a : K) (z : List P) (idxs : List ℕ) :
    SplitCert.H a (idxs.foldr (fun i acc => times (z.getD i []) acc) oneP) =
      (idxs.map (fun i => SplitCert.H a (z.getD i []))).prod := by
  induction idxs with
  | nil => simp [H_oneP]
  | cons i is ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, SplitCert.H_times, ih]

lemma H_termP {K : Type} [Field K] [NumberField K] (a : K) (z : List P) (t : A × List ℕ) :
    SplitCert.H a (termP z t) =
      C (SplitCert.val a t.1) * (t.2.map (fun i => SplitCert.H a (z.getD i []))).prod := by
  unfold termP
  rw [SplitCert.H_times, H_fold_prod]
  have hc : SplitCert.H a [(t.1, 0, 0)] = C (SplitCert.val a t.1) := by simp [SplitCert.H]
  rw [hc]

lemma H_substT {K : Type} [Field K] [NumberField K] (a : K) (z : List P) (g : T) :
    SplitCert.H a (substT z g) =
      (g.map (fun t => C (SplitCert.val a t.1) *
        (t.2.map (fun i => SplitCert.H a (z.getD i []))).prod)).sum := by
  induction g with
  | nil => simp [substT, SplitCert.H]
  | cons t g ih =>
    change SplitCert.H a (termP z t ++ substT z g) = _
    rw [SplitCert.H_append, H_termP, ih]
    simp

lemma aeval_substT {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (a : K) (u : Fin 2 → L) (z : List P) (g : T) :
    MvPolynomial.aeval u (SplitCert.H a (substT z g)) =
      (g.map (fun t => algebraMap K L (SplitCert.val a t.1) *
        (t.2.map (fun i => (z.map (fun q => MvPolynomial.aeval u (SplitCert.H a q))).getD i 0)).prod)).sum := by
  rw [H_substT, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, map_mul, aeval_C, map_list_prod, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  exact (getD_map_aeval a u z i).symm

lemma not_dvd_both_axes {K : Type} [Field K] [CharZero K]
    (f : MvPolynomial (Fin 2) K) (hf : Irreducible f)
    (gx gy : Polynomial ℤ) (hgx : gx ≠ 0) (hgy : gy ≠ 0)
    (h0 : f ∣ Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) gx)
    (h1 : f ∣ Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) gy) : False := by
  let φ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]
  have hφ_coeff : ∀ (p : MvPolynomial (Fin 2) K) (i j : ℕ),
      ((φ p).coeff j).coeff i = p.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      intro i j
      simp [map_add, hp, hq]
    | monomial s c =>
      intro i j
      have hterm : φ (monomial s c) =
          Polynomial.monomial (s 1) (Polynomial.monomial (s 0) c) := by
        rw [monomial_eq, map_mul, aeval_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        simp only [φ, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← mul_assoc]
        have halg : algebraMap K (Polynomial (Polynomial K)) c = Polynomial.C (Polynomial.C c) := by
          rw [IsScalarTower.algebraMap_apply K (Polynomial K) (Polynomial (Polynomial K)),
            Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]
        rw [halg, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.C_mul_X_pow_eq_monomial]
      rw [hterm, Polynomial.coeff_monomial]
      simp only [Finsupp.single_apply]
      split_ifs with h1'
      · rw [Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        simp only [Finsupp.single_apply]
        split_ifs with h0' hs hs
        · rfl
        · exfalso
          apply hs
          ext k
          fin_cases k
          · simpa using h0'
          · simpa using h1'
        · exfalso
          apply h0'
          have hk := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hs
          simpa using hk
        · rfl
      · rw [Polynomial.coeff_zero, MvPolynomial.coeff_monomial]
        split_ifs with hs
        · exfalso
          apply h1'
          have hk := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hs
          simpa using hk
        · rfl
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    ext s
    have hp := hφ_coeff p (s 0) (s 1)
    have hq := hφ_coeff q (s 0) (s 1)
    have hs : Finsupp.equivFunOnFinite.symm ![s 0, s 1] = s := by
      ext k
      fin_cases k <;> simp
    rw [hs] at hp hq
    rw [← hp, ← hq, hpq]
  have hφ_X0 (q : Polynomial K) : φ (Polynomial.aeval (X 0) q) = Polynomial.C q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPolynomial.algebraMap_eq, φ, aeval_C, aeval_X, Matrix.cons_val_zero]
      change Polynomial.C (Polynomial.C c) * (Polynomial.C Polynomial.X) ^ n = _
      rw [← map_pow, ← map_mul]
  have hψ_X0 (q : Polynomial K) : ψ (Polynomial.aeval (X 0) q) = q.map Polynomial.C := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, Polynomial.map_add, hp, hq]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPolynomial.algebraMap_eq, ψ, aeval_C, aeval_X, Matrix.cons_val_zero,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rfl
  have hψ_X1 (q : Polynomial K) : ψ (Polynomial.aeval (X 1) q) = Polynomial.C q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPolynomial.algebraMap_eq, ψ, aeval_C, aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change Polynomial.C (Polynomial.C c) * (Polynomial.C Polynomial.X) ^ n = _
      rw [← map_pow, ← map_mul]
  let gxK : Polynomial K := gx.map (algebraMap ℤ K)
  let gyK : Polynomial K := gy.map (algebraMap ℤ K)
  have hgxK : gxK ≠ 0 := by
    intro h
    apply hgx
    exact Polynomial.map_injective (algebraMap ℤ K) Int.cast_injective (h.trans (Polynomial.map_zero _).symm)
  have hgyK : gyK ≠ 0 := by
    intro h
    apply hgy
    exact Polynomial.map_injective (algebraMap ℤ K) Int.cast_injective (h.trans (Polynomial.map_zero _).symm)
  have haeval_gx : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) gx =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) gxK :=
    (Polynomial.aeval_map_algebraMap K (X 0) gx).symm
  have haeval_gy : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) gy =
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) gyK :=
    (Polynomial.aeval_map_algebraMap K (X 1) gy).symm
  obtain ⟨r0, hr0⟩ := h0
  rw [haeval_gx] at hr0
  have hφ_eq : φ f * φ r0 = Polynomial.C gxK := by
    rw [← map_mul, ← hr0, hφ_X0]
  have hφ_ne : φ f * φ r0 ≠ 0 := by
    rw [hφ_eq]
    exact Polynomial.C_ne_zero.mpr hgxK
  have hφ_deg : (φ f).natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul (left_ne_zero_of_mul hφ_ne) (right_ne_zero_of_mul hφ_ne)
    rw [hφ_eq, Polynomial.natDegree_C] at hdeg
    omega
  let u : Polynomial K := (φ f).coeff 0
  have hφf : φ f = Polynomial.C u := Polynomial.eq_C_of_natDegree_eq_zero hφ_deg
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply left_ne_zero_of_mul hφ_ne
    rw [hφf, hu0, map_zero]
  have hf_eq : f = Polynomial.aeval (X 0) u := hφ_inj (hφf.trans (hφ_X0 u).symm)
  obtain ⟨r1, hr1⟩ := h1
  rw [haeval_gy] at hr1
  have hψ_eq : ψ f * ψ r1 = Polynomial.C gyK := by
    rw [← map_mul, ← hr1, hψ_X1]
  have hψ_ne : ψ f * ψ r1 ≠ 0 := by
    rw [hψ_eq]
    exact Polynomial.C_ne_zero.mpr hgyK
  have hψ_deg : (ψ f).natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul (left_ne_zero_of_mul hψ_ne) (right_ne_zero_of_mul hψ_ne)
    rw [hψ_eq, Polynomial.natDegree_C] at hdeg
    omega
  have hu_deg : u.natDegree = 0 := by
    rw [hf_eq, hψ_X0, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective] at hψ_deg
    exact hψ_deg
  let c : K := u.coeff 0
  have hu_eq : u = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hu_ne
    rw [hu_eq, hc0, map_zero]
  have hfC : f = MvPolynomial.C c := by
    rw [hf_eq, hu_eq, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  exact hf.not_isUnit (hfC ▸ (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)

private lemma list_prod_flatMap {α M : Type} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map (fun x => (f x).prod)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]

private def monoList {m : ℕ} (j : Fin m) (n : ℕ) (s : Fin m →₀ ℕ) : List ℕ :=
  (List.finRange m).flatMap (fun i => List.replicate (s i) (i : ℕ)) ++
    List.replicate (n - ∑ i : Fin m, s i) (j : ℕ)

private lemma monoList_length {m : ℕ} (j : Fin m) (n : ℕ) (s : Fin m →₀ ℕ)
    (hle : ∑ i : Fin m, s i ≤ n) :
    (monoList j n s).length = n := by
  unfold monoList
  rw [List.length_append, List.length_flatMap, List.length_replicate]
  have hsum : ((List.finRange m).map (fun i => (List.replicate (s i) (i : ℕ)).length)).sum =
      ∑ i : Fin m, s i := by
    simp only [List.length_replicate, Fin.sum_univ_def]
  rw [hsum]
  omega

private lemma monoList_mem_lt {m : ℕ} (j : Fin m) (n : ℕ) (s : Fin m →₀ ℕ)
    {k : ℕ} (hk : k ∈ monoList j n s) : k < m := by
  unfold monoList at hk
  rcases List.mem_append.mp hk with h1 | h2
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h1
    rw [List.eq_of_mem_replicate hi]
    exact i.isLt
  · rw [List.eq_of_mem_replicate h2]
    exact j.isLt

private lemma monoList_prod {F : Type} [Field F] {m : ℕ} (j : Fin m) (n : ℕ)
    (s : Fin m →₀ ℕ) (hle : ∑ i : Fin m, s i ≤ n)
    (y : List F) (Z : Fin m → F) (hZj : Z j ≠ 0)
    (hy : ∀ i : Fin m, y.getD (i : ℕ) 0 = Z i) :
    ((monoList j n s).map (fun k => y.getD k 0)).prod =
      (Z j) ^ n * s.prod (fun i e => (Z i / Z j) ^ e) := by
  unfold monoList
  rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, hy j,
    List.map_flatMap, list_prod_flatMap]
  have hmap : ((List.finRange m).map (fun i =>
      ((List.replicate (s i) (i : ℕ)).map (fun k => y.getD k 0)).prod)).prod =
      ∏ i : Fin m, (Z i) ^ (s i) := by
    have hcongr : (List.finRange m).map (fun i =>
        ((List.replicate (s i) (i : ℕ)).map (fun k => y.getD k 0)).prod) =
        (List.finRange m).map (fun i => (Z i) ^ (s i)) := by
      apply List.map_congr_left
      intro i _
      rw [List.map_replicate, List.prod_replicate, hy i]
    rw [hcongr, ← Fin.prod_univ_def]
  rw [hmap, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hdiv : ∏ i : Fin m, (Z i / Z j) ^ (s i) =
      (∏ i : Fin m, (Z i) ^ (s i)) / (Z j) ^ (∑ i : Fin m, s i) := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdiv]
  have hpow : (Z j) ^ n = (Z j) ^ (n - ∑ i : Fin m, s i) * (Z j) ^ (∑ i : Fin m, s i) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hne : (Z j) ^ (∑ i : Fin m, s i) ≠ 0 := pow_ne_zero _ hZj
  rw [hpow]
  field_simp [hne]

private lemma exists_homog {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (w : Fin 2 → F) (z : List P)
    (j : Fin z.length) (hZj : MvPolynomial.aeval w (SplitCert.H a (z.get j)) ≠ 0)
    (n : ℕ) (M : MvPolynomial (Fin z.length) K) (hdeg : M.totalDegree ≤ n) :
    ∃ g : T,
      (∀ t ∈ g, t.2.length = n ∧ ∀ i ∈ t.2, i < z.length) ∧
      MvPolynomial.aeval w (SplitCert.H a (substT z g)) =
        (MvPolynomial.aeval w (SplitCert.H a (z.get j))) ^ n *
          MvPolynomial.aeval (fun i : Fin z.length =>
            MvPolynomial.aeval w (SplitCert.H a (z.get i)) /
              MvPolynomial.aeval w (SplitCert.H a (z.get j))) M := by
  classical
  let Z := fun i : Fin z.length => MvPolynomial.aeval w (SplitCert.H a (z.get i))
  let f := fun i : Fin z.length => Z i / Z j
  let liftK (c : K) : A := Classical.choose (SplitCert.valCover a ha c)
  have hliftK (c : K) : SplitCert.val a (liftK c) = c :=
    Classical.choose_spec (SplitCert.valCover a ha c)
  let g : T := M.support.toList.map (fun s => (liftK (M.coeff s), monoList j n s))
  have hs_le (s : Fin z.length →₀ ℕ) (hs : s ∈ M.support) : ∑ i : Fin z.length, s i ≤ n := by
    have h1 : s.sum (fun _ e => e) ≤ M.totalDegree :=
      Finset.le_sup (f := fun s : Fin z.length →₀ ℕ => s.sum (fun _ e => e)) hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    exact h1.trans hdeg
  refine ⟨g, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hs' : s ∈ M.support := Finset.mem_toList.mp hs
    exact ⟨monoList_length j n s (hs_le s hs'), fun k hk => monoList_mem_lt j n s hk⟩
  · rw [aeval_substT]
    let y := z.map (fun q => MvPolynomial.aeval w (SplitCert.H a q))
    have hy (i : Fin z.length) : y.getD (i : ℕ) 0 = Z i := by
      simp [y, Z, List.getD_eq_getElem?_getD, i.isLt, List.get_eq_getElem]
    have hterms : (g.map (fun t => algebraMap K F (SplitCert.val a t.1) *
        (t.2.map (fun i => y.getD i 0)).prod)).sum =
        (M.support.toList.map (fun s =>
          (Z j) ^ n * (algebraMap K F (M.coeff s) * s.prod (fun i e => (f i) ^ e)))).sum := by
      simp only [g, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s hs
      have hs' : s ∈ M.support := Finset.mem_toList.mp hs
      simp only [Function.comp_apply, hliftK]
      rw [monoList_prod j n s (hs_le s hs') y Z hZj hy]
      ring
    have hsum_map : (M.support.toList.map (fun s =>
        (Z j) ^ n * (algebraMap K F (M.coeff s) * s.prod (fun i e => (f i) ^ e)))).sum =
        ∑ s ∈ M.support, (Z j) ^ n * (algebraMap K F (M.coeff s) * s.prod (fun i e => (f i) ^ e)) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hterms, hsum_map, ← Finset.mul_sum]
    congr 1

private lemma mem_adjoin_ratio {K F : Type} [Field K] [Field F] [Algebra K F]
    {ι : Type} (f : ι → F) (hgen : IntermediateField.adjoin K (Set.range f) = ⊤) (x : F) :
    ∃ N D : MvPolynomial ι K,
      MvPolynomial.aeval f D ≠ 0 ∧ MvPolynomial.aeval f N = x * MvPolynomial.aeval f D := by
  by_cases hx : x = 0
  · refine ⟨0, 1, by simp, by simp [hx]⟩
  · have hmem : x ∈ IntermediateField.adjoin K (Set.range f) := by
      rw [hgen]; trivial
    obtain ⟨N, D, hND⟩ := (IntermediateField.mem_adjoin_range_iff K f x).mp hmem
    have hD : MvPolynomial.aeval f D ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hND
      exact hx hND
    exact ⟨N, D, hD, ((eq_div_iff hD).mp hND).symm⟩

theorem completeCert {K : Type} [Field K] [NumberField K] (a : K)
    (z_test : A × P → Bool) (l : A)
    (test : ∀ p, z_test (l, p) = true ↔ SplitCert.H a p = 0)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (p : P) (zs : List P)
    (hAbs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (SplitCert.H a p)))
    {F : Type} [Field F] [Algebra K F] (w : Fin 2 → F)
    (hw_ker : ∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ SplitCert.H a p ∣ q)
    (j : Fin zs.length) (hZj : MvPolynomial.aeval w (SplitCert.H a (zs.get j)) ≠ 0)
    (hZgen : IntermediateField.adjoin K (Set.range (fun i : Fin zs.length =>
      MvPolynomial.aeval w (SplitCert.H a (zs.get i)) /
        MvPolynomial.aeval w (SplitCert.H a (zs.get j)))) = ⊤) :
    ∃ s : Cert, checkCert z_test (l, p, zs) s = true := by
  classical
  have hIrred : Irreducible (SplitCert.H a p) := RatCoverGeom.irred_of_map _ hAbs
  let Z := fun i : Fin zs.length => MvPolynomial.aeval w (SplitCert.H a (zs.get i))
  let f := fun i : Fin zs.length => Z i / Z j
  obtain ⟨P0, Q0, hQ0, hPQ0⟩ := mem_adjoin_ratio f hZgen (w 0)
  obtain ⟨P1, Q1, hQ1, hPQ1⟩ := mem_adjoin_ratio f hZgen (w 1)
  let N0 : MvPolynomial (Fin zs.length) K := P0 * Q1
  let N1 : MvPolynomial (Fin zs.length) K := P1 * Q0
  let Dp : MvPolynomial (Fin zs.length) K := Q0 * Q1
  have hDp_ne : MvPolynomial.aeval f Dp ≠ 0 := by
    simp only [Dp, map_mul]
    exact mul_ne_zero hQ0 hQ1
  have hN0_eq : MvPolynomial.aeval f N0 = w 0 * MvPolynomial.aeval f Dp := by
    simp only [N0, Dp, map_mul, hPQ0]
    ring
  have hN1_eq : MvPolynomial.aeval f N1 = w 1 * MvPolynomial.aeval f Dp := by
    simp only [N1, Dp, map_mul, hPQ1]
    ring
  let n : ℕ := max 1 (max N0.totalDegree (max N1.totalDegree Dp.totalDegree))
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn0 : N0.totalDegree ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn1 : N1.totalDegree ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hnd : Dp.totalDegree ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨g0, hsame0, hev0⟩ := exists_homog a ha w zs j hZj n N0 hn0
  obtain ⟨g1, hsame1, hev1⟩ := exists_homog a ha w zs j hZj n N1 hn1
  obtain ⟨g2, hsame2, hev2⟩ := exists_homog a ha w zs j hZj n Dp hnd
  let r1 := substT zs g2
  have hr1_nz : MvPolynomial.aeval w (SplitCert.H a r1) ≠ 0 := by
    rw [hev2]
    exact mul_ne_zero (pow_ne_zero n hZj) hDp_ne
  have hr1_ndvd : ¬ SplitCert.H a p ∣ SplitCert.H a r1 := fun hd => hr1_nz ((hw_ker _).mpr hd)
  have h0_zero : MvPolynomial.aeval w (SplitCert.H a (substT zs g0) - X 0 * SplitCert.H a r1) = 0 := by
    rw [map_sub, map_mul, aeval_X, hev0, hev2]
    change (Z j) ^ n * MvPolynomial.aeval f N0 - w 0 * ((Z j) ^ n * MvPolynomial.aeval f Dp) = 0
    rw [hN0_eq]
    ring
  have h1_zero : MvPolynomial.aeval w (SplitCert.H a (substT zs g1) - X 1 * SplitCert.H a r1) = 0 := by
    rw [map_sub, map_mul, aeval_X, hev1, hev2]
    change (Z j) ^ n * MvPolynomial.aeval f N1 - w 1 * ((Z j) ^ n * MvPolynomial.aeval f Dp) = 0
    rw [hN1_eq]
    ring
  obtain ⟨Q0', hQ0'⟩ := (hw_ker _).mp h0_zero
  obtain ⟨Q1', hQ1'⟩ := (hw_ker _).mp h1_zero
  obtain ⟨q0, hq0⟩ := SplitCert.ontoH a ha Q0'
  obtain ⟨q1, hq1⟩ := SplitCert.ontoH a ha Q1'
  obtain ⟨gx, hgx, U0, V0, hUV0⟩ := RatCoverGeom.eliminants_pair _ _ hIrred hr1_ndvd 0
  obtain ⟨gy, hgy, U1, V1, hUV1⟩ := RatCoverGeom.eliminants_pair _ _ hIrred hr1_ndvd 1
  obtain ⟨ex, hex⟩ := SplitBound.onto gx
  obtain ⟨ey, hey⟩ := SplitBound.onto gy
  obtain ⟨u0, hu0⟩ := SplitCert.ontoH a ha U0
  obtain ⟨v0, hv0⟩ := SplitCert.ontoH a ha V0
  obtain ⟨u1, hu1⟩ := SplitCert.ontoH a ha U1
  obtain ⟨v1, hv1⟩ := SplitCert.ontoH a ha V1
  refine ⟨((n, ex, ey), ([g0, g1, g2], [q0, q1, u0, v0, u1, v1])), ?_⟩
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, sameB_iff,
    eqZ_iff a z_test l test, RootC.nz_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_pos, hsame0⟩, hsame1⟩, hsame2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · change SplitCert.H a (substT zs g0) = SplitCert.H a (times varX r1 ++ times p q0)
    rw [SplitCert.H_append, SplitCert.H_times, SplitCert.H_times, H_varX, hq0]
    exact eq_add_of_sub_eq' hQ0'
  · change SplitCert.H a (substT zs g1) = SplitCert.H a (times varY r1 ++ times p q1)
    rw [SplitCert.H_append, SplitCert.H_times, SplitCert.H_times, H_varY, hq1]
    exact eq_add_of_sub_eq' hQ1'
  · change SplitBound.poly ex ≠ 0; rwa [hex]
  · change SplitBound.poly ey ≠ 0; rwa [hey]
  · change SplitCert.H a (times u0 p ++ times v0 r1) = SplitCert.H a (SplitBound.ux ex)
    rw [SplitCert.H_append, SplitCert.H_times, SplitCert.H_times, hu0, hv0, H_ux a ex, hex]
    exact hUV0
  · change SplitCert.H a (times u1 p ++ times v1 r1) = SplitCert.H a (SplitBound.uy ey)
    rw [SplitCert.H_append, SplitCert.H_times, SplitCert.H_times, hu1, hv1, H_uy a ey, hey]
    exact hUV1

theorem soundCert {K : Type} [Field K] [NumberField K] (a : K)
    (z_test : A × P → Bool) (l : A)
    (test : ∀ p, z_test (l, p) = true ↔ SplitCert.H a p = 0)
    (p : P) (zs : List P)
    (hAbs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (SplitCert.H a p)))
    (s : Cert) (hs : checkCert z_test (l, p, zs) s = true) :
    let r : Out := buildOut zs s.2.1
    ¬ SplitCert.H a p ∣ SplitCert.H a r.1 ∧
    (∃ n : ℕ, 0 < n ∧
      (∀ t ∈ r.2.1, t.2.length = n ∧ ∀ i ∈ t.2, i < zs.length) ∧
      (∀ t ∈ r.2.2.1, t.2.length = n ∧ ∀ i ∈ t.2, i < zs.length) ∧
      (∀ t ∈ r.2.2.2, t.2.length = n ∧ ∀ i ∈ t.2, i < zs.length)) ∧
    ∀ (L : Type) [Field L] [Algebra K L] (u : Fin 2 → L),
      MvPolynomial.aeval u (SplitCert.H a p) = 0 →
      let y := zs.map (fun q => MvPolynomial.aeval u (SplitCert.H a q))
      let eval := fun g : T =>
        (g.map (fun t => algebraMap K L (SplitCert.val a t.1) *
          (t.2.map (fun i => y.getD i 0)).prod)).sum
      let d := MvPolynomial.aeval u (SplitCert.H a r.1)
      eval r.2.2.2 = d ∧ eval r.2.1 = u 0 * d ∧ eval r.2.2.1 = u 1 * d ∧
        (d ≠ 0 → ∃ i : Fin zs.length, MvPolynomial.aeval u (SplitCert.H a (zs.get i)) ≠ 0) := by
  intro r
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, sameB_iff,
    eqZ_iff a z_test l test, RootC.nz_iff] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_pos, hsame0⟩, hsame1⟩, hsame2⟩, hid0⟩, hid1⟩,
    hex_nz⟩, hey_nz⟩, helim0⟩, helim1⟩
  have hIrred : Irreducible (SplitCert.H a p) := RatCoverGeom.irred_of_map _ hAbs
  refine ⟨?_, ⟨s.1.1, hn_pos, hsame0, hsame1, hsame2⟩, ?_⟩
  · intro hdvd
    have h0 : SplitCert.H a p ∣ Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (SplitBound.poly s.1.2.1) := by
      rw [← H_ux a s.1.2.1, ← helim0, SplitCert.H_append, SplitCert.H_times, SplitCert.H_times]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd _)
    have h1 : SplitCert.H a p ∣ Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) (SplitBound.poly s.1.2.2) := by
      rw [← H_uy a s.1.2.2, ← helim1, SplitCert.H_append, SplitCert.H_times, SplitCert.H_times]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd _)
    exact not_dvd_both_axes (SplitCert.H a p) hIrred _ _ hex_nz hey_nz h0 h1
  · intro L _ _ u hu y eval d
    have hev2 : eval r.2.2.2 = d := (aeval_substT a u zs r.2.2.2).symm
    refine ⟨hev2, ?_, ?_, ?_⟩
    · have h1 := congrArg (MvPolynomial.aeval u) hid0
      rw [aeval_substT a u zs (s.2.1.getD 0 []), SplitCert.H_append, SplitCert.H_times,
        SplitCert.H_times, H_varX, map_add, map_mul, map_mul, aeval_X, hu, zero_mul, add_zero] at h1
      exact h1
    · have h1 := congrArg (MvPolynomial.aeval u) hid1
      rw [aeval_substT a u zs (s.2.1.getD 1 []), SplitCert.H_append, SplitCert.H_times,
        SplitCert.H_times, H_varY, map_add, map_mul, map_mul, aeval_X, hu, zero_mul, add_zero] at h1
      exact h1
    · intro hd
      by_contra hall
      push Not at hall
      apply hd
      rw [← hev2]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hlen, hlt⟩ := hsame2 t ht
      cases hts : t.2 with
      | nil =>
        rw [hts] at hlen
        simp at hlen
        omega
      | cons k ks =>
        have hk : k < zs.length := hlt k (by rw [hts]; exact List.mem_cons_self ..)
        have hyk : y.getD k 0 = 0 := by
          have := hall ⟨k, hk⟩
          simpa [y, List.getD_eq_getElem?_getD, hk, List.get_eq_getElem] using this
        rw [List.map_cons, List.prod_cons, hyk, zero_mul, mul_zero]

end

end Algebra

end FixedModelInverse

theorem Conjectures.CenterManuscripts.IntegralFixedModelInverse : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let T := List (A × List ℕ); let same := fun (n m : ℕ) (g : T) => ∀ t ∈ g, t.2.length = n ∧ ∀ i ∈ t.2, i < m; ∃ inv : A × P × List P →. (P × T × T × T), Partrec inv ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (p : P) (z : List P), Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)) → ∀ (F : Type) [Field F] [Algebra K F] (w : Fin 2 → F), (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ H a p ∣ q)) → (let Z := fun i : Fin z.length => MvPolynomial.aeval w (H a (z.get i)); ∃ j : Fin z.length, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) → ∃ r ∈ inv (l,p,z), ¬ H a p ∣ H a r.1 ∧ (∃ n : ℕ, 0 < n ∧ same n z.length r.2.1 ∧ same n z.length r.2.2.1 ∧ same n z.length r.2.2.2) ∧ ∀ (L : Type) [Field L] [Algebra K L] (u : Fin 2 → L), MvPolynomial.aeval u (H a p) = 0 → let y := z.map (fun q => MvPolynomial.aeval u (H a q)); let eval := fun g : T => (g.map (fun t => algebraMap K L (val a t.1) * (t.2.map (fun i => y.getD i 0)).prod)).sum; let d := MvPolynomial.aeval u (H a r.1); eval r.2.2.2 = d ∧ eval r.2.1 = u 0 * d ∧ eval r.2.2.1 = u 1 * d ∧ (d ≠ 0 → ∃ i : Fin z.length, MvPolynomial.aeval u (H a (z.get i)) ≠ 0)) := by
  classical
  intro A P pol valid val H T same
  obtain ⟨z_test, cz, tz⟩ := SplitCert.identTest
  obtain ⟨seek, cSeek, sSeek⟩ := FieldSysCommon.search (FixedModelInverse.checkCertC cz)
  let inv : FixedModelInverse.Inp →. FixedModelInverse.Out :=
    fun inp => (seek inp).map (fun s => FixedModelInverse.buildOut inp.2.2 s.2.1)
  have cinv : Partrec inv :=
    cSeek.map (FixedModelInverse.buildOutC.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp (Computable.snd.comp Computable.snd))).to₂
  refine ⟨inv, cinv, ?_⟩
  intro K _ _ a l hl p zs hAbs F _ _ w hw hZ
  have test : ∀ q : P, z_test (l, q) = true ↔ SplitCert.H a q = 0 := tz K a l hl
  obtain ⟨j, hZj, hZgen⟩ := hZ
  obtain ⟨s, hs_mem, hs_ok⟩ := sSeek (l, p, zs)
    (FixedModelInverse.completeCert a z_test l test hl.2 p zs hAbs w hw.2 j hZj hZgen)
  refine ⟨FixedModelInverse.buildOut zs s.2.1, Part.mem_map _ hs_mem, ?_⟩
  exact FixedModelInverse.soundCert a z_test l test p zs hAbs s hs_ok
