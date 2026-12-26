import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Bounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Determinant
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.TranslateBounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Zero.Eliminate
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Zero.Tangent
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Zero.Wronskian
import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part058
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.MvPolynomial.Expand

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.ProjWeights
section FileProjWeights
section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
  {d : ℝ} {f : WP σ s R}

theorem Deg.coadd_energy (hf : Deg (energy p) d f) :
    Deg (Sum.elim (energy p) (energy p)) d (coadd p f) := by
  apply hf.waeval_energy
  intro i
  apply WEnergy.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;>
    exact Deg.X le_rfl

theorem Deg.energy_invDeriv (hf : Deg (energy p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (energy p) (d - Finsupp.weight (energy p) m) (invDeriv p m f) :=
  hf.coadd_energy.coeffL m

end OAI.NumberTheory.ABC.Witt

namespace Consecutive.WittGrid.Projection
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero
open Finsupp (weight)

variable {σ R : Type*} [CommRing R] {p s : ℕ}
  {d e : ℝ} {f g : WP σ s R} {L : σ → ℕ}

variable [DecidableEq σ]

structure Bounds (p : ℕ) (L : σ → ℕ) (d : ℝ) (f : WP σ s R) : Prop where
  en : Deg (energy p) d f
  row : ∀ i, Deg (scaledWt p (fun j => if j = i then 1 else 0)) (L i * d) f

namespace Bounds

theorem zero : Bounds p L d (0 : WP σ s R) :=
  ⟨Deg.zero, fun _ => Deg.zero⟩

theorem one : Bounds p L 0 (1 : WP σ s R) :=
  ⟨Deg.one le_rfl, fun _ => Deg.one (by simp)⟩

theorem mono (hf : Bounds p L d f) (hd : d ≤ e) : Bounds p L e f :=
  ⟨hf.en.mono hd, fun i => (hf.row i).mono (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))⟩

theorem add (hf : Bounds p L d f) (hg : Bounds p L d g) : Bounds p L d (f + g) :=
  ⟨hf.en.add hg.en, fun i => (hf.row i).add (hg.row i)⟩

theorem C_mul (hf : Bounds p L d f) (u : R) : Bounds p L d (C u * f) :=
  ⟨hf.en.C_mul _, fun i => (hf.row i).C_mul _⟩

theorem mul (hf : Bounds p L d f) (hg : Bounds p L e g) : Bounds p L (d + e) (f * g) :=
  ⟨hf.en.mul hg.en, fun i => by rw [mul_add]; exact (hf.row i).mul (hg.row i)⟩

theorem pow (hf : Bounds p L d f) (n : ℕ) : Bounds p L (n * d) (f ^ n) :=
  ⟨hf.en.pow n, fun i => by rw [mul_left_comm]; exact (hf.row i).pow n⟩

theorem det {ι : Type*} [DecidableEq ι] [Fintype ι] {M : Matrix ι ι (WP σ s R)}
    (h : ∀ i j, Bounds p L d (M i j)) : Bounds p L (Fintype.card ι * d) M.det := by
  refine ⟨?_, fun i => ?_⟩
  · simpa using Deg.det (c := fun _ => d) (fun i j => (h i j).en)
  · simpa [mul_left_comm] using
      Deg.det (c := fun _ => L i * d) (fun u v => (h u v).row i)

variable [Fact p.Prime]

theorem deriv (hf : Bounds p L d f) (m : σ × Fin s →₀ ℕ) :
    Bounds p L d (invDeriv p m f) := by
  refine ⟨(hf.en.energy_invDeriv m).mono
    (sub_le_self _ (weight_nonneg (energy_nonneg p) _)), fun i => ?_⟩
  exact ((hf.row i).invDeriv_scaled m).mono (sub_le_self _
    (weight_nonneg (scaledWt_nonneg p (fun j => by split <;> simp)) _))

theorem iterate (hf : Bounds p L d f) (i : σ) (k : Fin s) (n : ℕ) :
    Bounds p L d ((D p i k)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply', D_apply]
    exact ih.deriv _

theorem root [CharP R p] [IsDomain R] (hf : Bounds p L (p * d) (f ^ p)) :
    Bounds p L d f :=
  ⟨hf.en.of_frobenius, fun i => by
    have h := hf.row i
    rw [mul_left_comm] at h
    exact h.of_frobenius⟩

end Bounds

variable [Fact p.Prime]

theorem Bounds.base [NeZero s] {a : ℕ} (hf : Bounds p L a f) (ha : a < p) :
    ∃ B : MvPolynomial σ R, rename (fun i => (i, (0 : Fin s))) B = f ∧
      ∀ i, B.degreeOf i ≤ L i * a := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  obtain ⟨B, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, j⟩ hij
      by_cases hj : j = 0
      · exact ⟨i, by rw [hj]⟩
      · have h : 1 ≤ j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        have h' : (p : ℝ) ≤ energy p (i,j) := by
          change (p : ℝ) ≤ j.val * (p : ℝ) ^ j.val
          nth_rw 1 [← one_mul (p : ℝ)]
          exact mul_le_mul (Nat.one_le_cast.mpr h)
            ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h)) (by positivity) (by positivity)
        exact ((h'.trans (hf.en.le_of_mem_vars (energy_nonneg p) hij)).not_gt
          (Nat.cast_lt.mpr ha)).elim)
  refine ⟨B, rfl, fun i => degreeOf_le_iff.mpr fun m hm => ?_⟩
  let v : σ → ℝ := fun j => if j = i then 1 else 0
  have h := (hf.row i).rename (v := v) (j := Prod.fst) (fun u => by
    change v u.1 ≤ v u.1 * wt p u
    exact le_mul_of_one_le_right (by unfold v; split <;> simp) (one_le_wt _ _))
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  have hi := (nsmul_le_weight (w := v) (fun j => by unfold v; split <;> simp) m i).trans (h m hm)
  simp only [v, ite_true, nsmul_eq_mul, mul_one] at hi
  exact_mod_cast hi

omit [DecidableEq σ] in

theorem invDeriv_pow [CharP R p] (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p (p • m) (f ^ p) = (invDeriv p m f) ^ p := by
  rw [invDeriv_apply, invDeriv_apply, map_pow, map_pow, ← map_frobenius_expand, coeff_map_apply, coeff,
    coeff_expand_smul _ (Fact.out (p := p.Prime)).ne_zero, frobenius_def]

omit [DecidableEq σ] in

theorem invDeriv_compose (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = ∑ k ∈ invSupport p f,
      C (coeff m (invDeriv p n (monomial k (1 : R)))) * invDeriv p k f := by
  classical
  ext t
  change coeff t _ = coeff t _
  rw [coeff_invDeriv_comm, invDeriv_comm]
  have hs : (invDeriv p t f).support ⊆ invSupport p f := by
    intro k hk
    rw [mem_invSupport_iff]
    have he : coeff k (invDeriv p t f) ≠ 0 := mem_support_iff.mp hk
    rw [coeff_invDeriv_comm] at he
    exact fun h => he (by rw [h, coeff_zero_apply])
  have hs' : invDeriv p t f =
      ∑ k ∈ invSupport p f, coeff k (invDeriv p t f) • monomial k (1 : R) := by
    refine (as_sum _).trans ?_
    simp only [smul_monomial, smul_eq_mul, mul_one]
    exact Finset.sum_subset hs fun k _ hk => by
      rw [notMem_support_iff.mp hk, map_zero]
  rw [hs', map_sum, coeff_sum_apply, coeff_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul_apply, coeff_C_mul_apply, smul_eq_mul, coeff_invDeriv_comm p k t, mul_comm]

omit [DecidableEq σ] in

theorem compose_weight (m n k : σ × Fin s →₀ ℕ)
    (hc : coeff m (invDeriv p n (monomial k (1 : R))) ≠ 0) :
    weight (wt p) k = weight (wt p) m + weight (wt p) n := by
  have hh : Homog (wt p) (weight (wt p) k) (monomial k (1 : R)) := Homog.monomial rfl
  exact (eq_sub_iff_add_eq.mp (hh.invDeriv n m (mem_support_iff.mpr hc))).symm

end Consecutive.WittGrid.Projection
end
end
end FileProjWeights

-- Runs.ProjCalculus
section FileProjCalculus
section
noncomputable section

namespace Consecutive.WittGrid.Projection
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero
open Finsupp (weight)

variable {σ R : Type*} [CommRing R] [DecidableEq σ] {p s : ℕ} [Fact p.Prime]
  {f g h : WP σ s R} {L : σ → ℕ} {d e r t : ℝ}

inductive Exposure (p : ℕ) [Fact p.Prime] (L : σ → ℕ) (d r : ℝ) (f : WP σ s R) :
    WP σ s R → Prop
  | zero : Exposure p L d r f 0
  | add {g h : WP σ s R} : Exposure p L d r f g → Exposure p L d r f h →
      Exposure p L d r f (g + h)
  | term {b : WP σ s R} {m : σ × Fin s →₀ ℕ} :
      Bounds p L d b → weight (wt p) m ≤ r → Exposure p L d r f (b * invDeriv p m f)

namespace Exposure

theorem self (f : WP σ s R) : Exposure p L 0 0 f f := by
  simpa using term (f := f) (p := p) (L := L) (m := 0)
    (b := 1) (r := 0) Bounds.one (by simp)

theorem sum {ι : Type*} {S : Finset ι} {u : ι → WP σ s R}
    (hu : ∀ i ∈ S, Exposure p L d r f (u i)) : Exposure p L d r f (∑ i ∈ S, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hu

theorem mono (hg : Exposure p L d r f g) (hd : d ≤ e) (hr : r ≤ t) :
    Exposure p L e t f g := by
  induction hg with
  | zero => exact zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | term hb hm => exact term (hb.mono hd) (hm.trans hr)

theorem mul (hg : Exposure p L d r f g) (hh : Bounds p L e h) :
    Exposure p L (e + d) r f (h * g) := by
  induction hg with
  | zero => rw [mul_zero]; exact zero
  | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
  | term hb hm => rw [← mul_assoc]; exact term (hh.mul hb) hm

private theorem double {b : WP σ s R} (hb : Bounds p L d b) (m n : σ × Fin s →₀ ℕ) :
    Exposure p L d (weight (wt p) m + weight (wt p) n) f
      (b * invDeriv p m (invDeriv p n f)) := by
  rw [invDeriv_compose, Finset.mul_sum]
  refine sum fun k _ => ?_
  by_cases h : coeff m (invDeriv p n (monomial k (1 : R))) = 0
  · rw [h, map_zero, zero_mul, mul_zero]
    exact zero
  rw [← mul_assoc, mul_comm b]
  exact term (hb.C_mul _) (compose_weight m n k h).le

theorem deriv (hg : Exposure p L d r f g) (m : σ × Fin s →₀ ℕ) :
    Exposure p L d (r + weight (wt p) m) f (invDeriv p m g) := by
  induction hg with
  | zero => rw [map_zero]; exact zero
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | @term b n hb hn =>
    rw [invDeriv_mul]
    refine sum fun i hi => (double (hb.deriv i.1) i.2 n).mono le_rfl ?_
    rw [← Finset.mem_antidiagonal.mp hi, map_add, add_comm _ (weight _ n)]
    exact add_le_add hn (le_add_of_nonneg_left (weight_nonneg (wt_nonneg p) _))

theorem iterate (hg : Exposure p L d r f g) (i : σ) (k : Fin s) (n : ℕ) :
    Exposure p L d (r + n * (p : ℝ) ^ k.val) f ((D p i k)^[n] g) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', D_apply, Nat.cast_add_one, add_mul,
      one_mul, ← add_assoc]
    simpa [Finsupp.weight_single, wt] using ih.deriv (Finsupp.single (i,k) 1)

theorem trans (hg : Exposure p L d r f g) (hh : Exposure p L e t g h) :
    Exposure p L (e + d) (r + t) f h := by
  induction hh with
  | zero => exact zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | term hb hm => exact ((hg.deriv _).mul hb).mono le_rfl (by gcongr)

theorem frobenius [CharP R p] (hg : Exposure p L d r f g) :
    Exposure p L (p * d) (p * r) (f ^ p) (g ^ p) := by
  induction hg with
  | zero => rw [zero_pow (Fact.out (p := p.Prime)).ne_zero]; exact zero
  | add _ _ h₁ h₂ => rw [add_pow_char]; exact h₁.add h₂
  | term hb hm =>
    rw [mul_pow, ← invDeriv_pow]
    refine term (hb.pow p) ?_
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

theorem coefficients (hg : Exposure p L d r f g) :
    ∃ R' : (σ × Fin s →₀ ℕ) → WP σ s R, (∀ m, Bounds p L d (R' m)) ∧
      g = ∑ m ∈ (invSupport p f).filter (fun m => weight (wt p) m ≤ r),
        R' m * invDeriv p m f := by
  induction hg with
  | zero => exact ⟨0, fun _ => Bounds.zero, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨u, hu, rfl⟩ := h₁
    obtain ⟨v, hv, rfl⟩ := h₂
    exact ⟨u + v, fun m => (hu m).add (hv m),
      by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  | @term b n hb hn =>
    refine ⟨fun m => if m = n then b else 0, fun m => ?_, ?_⟩
    · dsimp only
      split
      · exact hb
      · exact Bounds.zero
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_filter,
      mem_invSupport_iff, hn, and_true]
    split
    · rfl
    next h =>
      have hz : invDeriv p n f = 0 := by
        by_contra hne
        exact h (Finset.mem_filter.mpr ⟨mem_invSupport_iff.mpr hne, hn⟩)
      rw [hz, mul_zero]

end Exposure

end Consecutive.WittGrid.Projection
end
end
end FileProjCalculus

-- Runs.ProjWronskian
section FileProjWronskian
section
noncomputable section

namespace Consecutive.WittGrid.Projection
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero
open Finsupp (weight)

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
  {f g : WP σ s K} {L : σ → ℕ} {d r : ℝ} {a : ℕ} {k l : Fin s}

private theorem preserve (i : σ) (u : Fin s) {j : σ} {v : Fin s}
    (h : D p j v g = 0) (n : ℕ) : D p j v ((D p i u)^[n] g) = 0 := by
  rw [(commute_D p j i v u).iterate_right n g, h]
  exact Function.iterate_fixed (map_zero _) _

private theorem lastD (i : σ) (u : Fin s) (hg : g ≠ 0) {b : ℕ}
    (h : (D p i u)^[b] g = 0) :
    ∃ n < b, (D p i u)^[n] g ≠ 0 ∧ ∀ m > n, (D p i u)^[m] g = 0 := by
  induction b with
  | zero => exact (hg h).elim
  | succ b ih =>
    by_cases hz : (D p i u)^[b] g = 0
    · obtain ⟨n, hn, he⟩ := ih hz
      exact ⟨n, by omega, he⟩
    refine ⟨b, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, h]
    exact Function.iterate_fixed (map_zero _) _

theorem energy_iterate (i : σ) (u : Fin s) (hg : Deg (energy p) d g) (n : ℕ) :
    Deg (energy p) (d - n * (u.val * ((p : ℝ) ^ Fin.val (u : Fin s)))) ((D p i u)^[n] g) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add_one, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, energy, wt] using
      ih.energy_invDeriv (Finsupp.single (i, u) 1)

theorem vanishD (i : σ) (hk : 1 ≤ k.val) (hg : Deg (energy p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) g) :
    (D p i k)^[a + 1] g = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (energy_nonneg p)).high ?_) (energy_iterate i k hg (a + 1))
  rw [sub_neg, ← mul_assoc]
  exact mul_lt_mul_of_pos_right ((Nat.cast_lt.mpr (Nat.lt_succ_self a)).trans_le
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hk))) (by positivity)

variable [DecidableEq σ]

theorem expose_det {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) (WP σ s K)}
    (h : ∀ i j, Bounds p L d (M i j)) (hc : ∀ i, Exposure p L d r f (M i 0)) :
    Exposure p L ((n + 1 : ℝ) * d) r f M.det := by
  rw [Matrix.det_succ_column_zero, add_mul, one_mul]
  refine Exposure.sum fun i _ => ?_
  rw [mul_right_comm]
  refine (hc i).mul ?_
  have hm : Bounds p L (Fintype.card (Fin n) * d) (M.submatrix i.succAbove Fin.succ).det :=
    Bounds.det fun _ _ => h _ _
  rw [Fintype.card_fin] at hm
  simpa only [map_pow, map_neg, map_one] using hm.C_mul ((-1 : K) ^ i.val)

variable [CharP K p]

theorem eliminate (hkl : k.val = l.val + 1) (i : σ) (hg : g ≠ 0)
    (hd : Bounds p L (a * ((p : ℝ) ^ Fin.val (k : Fin s))) g) (hx : Exposure p L (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f g) :
    ∃ q, q ≠ 0 ∧ Bounds p L (jump a * ((p : ℝ) ^ Fin.val (k : Fin s))) q ∧
      Exposure p L (jump a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r + a * ((p : ℝ) ^ Fin.val (l : Fin s))) f q ∧
      D p i k q = 0 ∧ ∀ j, D p j k g = 0 → D p j k q = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hg (vanishD i (by omega) hd.en)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] g)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) g n hne hkill
  have hM (x y : Fin (n + 1)) : Bounds p L (a * ((p : ℝ) ^ Fin.val (k : Fin s))) (M x y) :=
    ((hd.iterate i k y.val).iterate i l x.val)
  have hd' : ((n : ℝ) + 1) * (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ≤ jump a * ((p : ℝ) ^ Fin.val (k : Fin s)) := by
    rw [jump, Nat.cast_mul, Nat.cast_add_one, mul_assoc]
    gcongr
    omega
  refine ⟨M.det, hne', ?_, ?_, hz, ?_⟩
  · exact (Bounds.det hM).mono (by rw [Fintype.card_fin, Nat.cast_add_one]; exact hd')
  · refine (expose_det (r := r + a * ((p : ℝ) ^ Fin.val (l : Fin s))) hM (fun x => ?_)).mono hd' le_rfl
    exact (hx.iterate i l x.val).mono le_rfl (by gcongr; omega)
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

theorem eliminate_set (hkl : k.val = l.val + 1) (hf : f ≠ 0)
    (hd : Bounds p L (a * ((p : ℝ) ^ Fin.val (k : Fin s))) f) (t : Finset σ) :
    ∃ q, q ≠ 0 ∧ Bounds p L (jump^[t.card] a * ((p : ℝ) ^ Fin.val (k : Fin s))) q ∧
      Exposure p L (jump^[t.card] a * ((p : ℝ) ^ Fin.val (k : Fin s))) (jump^[t.card] a * ((p : ℝ) ^ Fin.val (l : Fin s))) f q ∧
      ∀ i ∈ t, D p i k q = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨f, hf, by simpa, (Exposure.self _).mono (by positivity) (by positivity), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, hg', hx, hkill⟩ := ih
    obtain ⟨q, hq, hq', hx', hqi, hpres⟩ := eliminate hkl i hg hg' hx
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq, hq', hx'.mono le_rfl ?_, ?_⟩
    · rw [← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (double_le_jump _)) (by positivity)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

variable [NeZero s]

theorem kill_base (hg : g ≠ 0) (hd : Bounds p L d g)
    (hx : Exposure p L d r f g) (h : ∀ i, D p i k g = 0) (t : Finset σ) :
    ∃ q, q ≠ 0 ∧ Bounds p L d q ∧ Exposure p L d (r + t.card * ((p : ℝ) ^ Fin.val (k : Fin s))) f q ∧
      (∀ i, D p i k q = 0) ∧ ∀ i ∈ t, D p i 0 q = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨g, hg, hd, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨q, hq, hq', hx', htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hq he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, hne, hq'.iterate i 0 n, (hx'.iterate i 0 n).mono le_rfl ?_,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one, add_mul, one_mul, ← add_assoc]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

variable [PerfectRing K p] [Fintype σ]

theorem descend (hkl : k.val = l.val + 1) (ha : jump^[(Fintype.card σ)] a ≤ p)
    (hf : f ≠ 0) (hd : Bounds p L (a * ((p : ℝ) ^ Fin.val (k : Fin s))) f) :
    ∃ g, g ≠ 0 ∧ Bounds p L (jump^[(Fintype.card σ)] a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      Exposure p L (jump^[(Fintype.card σ)] a * ((p : ℝ) ^ Fin.val (k : Fin s))) (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ Fin.val (k : Fin s))) f (g ^ p) := by
  obtain ⟨q, hq, hq', hx, hkill⟩ := eliminate_set hkl hf hd Finset.univ
  rw [Finset.card_univ] at hq' hx
  obtain ⟨u, hu, hu', he, _, hbase⟩ := kill_base hq hq' hx
    (fun i => hkill i (Finset.mem_univ i)) Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ] at he
  refine ⟨g, (pow_ne_zero_iff (Fact.out (p := p.Prime)).ne_zero).mp hu, ?_,
    he.mono le_rfl ?_⟩
  · rw [hkl, pow_succ', mul_left_comm] at hu'
    exact hu'.root
  · rw [add_mul, one_mul, add_comm]
    refine add_le_add le_rfl ?_
    rw [hkl, pow_succ']
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)

end Consecutive.WittGrid.Projection
end
end
end FileProjWronskian

-- Runs.Proj
section FileProj
section
noncomputable section

namespace Consecutive.WittGrid.Projection
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero
open Finsupp (weight)

variable {σ K : Type*} [Field K] [DecidableEq σ] [Fintype σ]
  {p s : ℕ} [NeZero s] [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {L : σ → ℕ} {f : WP σ s K}

theorem le_limit (n m a : ℕ) : a ≤ (jump^[m])^[n] a := by
  have h (u : ℕ) : u ≤ jump^[m] u := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (h _)

theorem project (k a : ℕ) (hk : k < s) (ha : (jump^[(Fintype.card σ)])^[k] a < p)
    (hf : f ≠ 0) (hd : Bounds p L (a * ((p : ℝ) ^ (k : ℕ))) f) :
    ∃ B : MvPolynomial σ K, B ≠ 0 ∧
      (∀ i, B.degreeOf i ≤ L i * (jump^[(Fintype.card σ)])^[k] a) ∧
      Exposure p L (k * ((jump^[(Fintype.card σ)])^[k] a * ((p : ℝ) ^ (k : ℕ)))) (k * (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ (k : ℕ)))) f
        ((rename (fun i => (i, (0 : Fin s))) B) ^ (p ^ k)) := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hd
    obtain ⟨B, rfl, hB⟩ := hd.base ha
    refine ⟨B, fun h => hf (by rw [h, map_zero]), hB, ?_⟩
    simpa using Exposure.self (p := p) (L := L) (rename (fun i => (i,(0 : Fin s))) B)
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨g, hg, hg', hx⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_limit ..).trans ha.le) hf hd
    obtain ⟨B, hB, hb, he⟩ := ih _ (by omega) ha hg hg'
    refine ⟨B, hB, hb, ?_⟩
    rw [pow_succ p, pow_mul]
    refine (hx.trans he.frobenius).mono ?_ ?_
    · change _ + ↑(jump^[(Fintype.card σ)] a) * ((p : ℝ) ^ (k+1 : ℕ)) ≤ _
      rw [Nat.cast_add_one, add_mul (k : ℝ), one_mul, pow_succ', mul_left_comm (p : ℝ),
        mul_left_comm (p : ℝ)]
      gcongr
      exact le_limit ..
    · change ((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ (k+1 : ℕ)) + _ ≤ _
      rw [Nat.cast_add_one, add_mul (k : ℝ), one_mul, pow_succ', add_comm,
        mul_left_comm (p : ℝ), mul_left_comm (p : ℝ)]

def constant (n s a : ℕ) : ℕ := s * (jump^[n])^[s - 1] a

theorem projection {a : ℕ} (ha : (jump^[(Fintype.card σ)])^[s - 1] a < p)
    (hf : f ≠ 0) (hd : Bounds p L (a * ((p : ℝ) ^ (s - 1 : ℕ))) f) :
    ∃ (B : MvPolynomial σ K) (S : Finset (σ × Fin s →₀ ℕ))
      (u : (σ × Fin s →₀ ℕ) → WP σ s K),
      B ≠ 0 ∧ (∀ i, B.degreeOf i ≤ L i * (jump^[(Fintype.card σ)])^[s - 1] a) ∧
      (∀ m ∈ S, weight (wt p) m ≤ ((s - 1 : ℕ) : ℝ) * (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ (s - 1 : ℕ)))) ∧
      (∀ m, Bounds p L (constant (Fintype.card σ) s a * ((p : ℝ) ^ (s - 1 : ℕ))) (u m)) ∧
      (rename (fun i => (i, (0 : Fin s))) B) ^ (p ^ (s-1)) =
        ∑ m ∈ S, u m * invDeriv p m f := by
  obtain ⟨B, hB, hb, he⟩ := project (s-1) a (Nat.sub_lt (NeZero.pos s) (by decide)) ha hf hd
  obtain ⟨u, hu, he⟩ := he.coefficients
  refine ⟨B, _, u, hB, hb, ?_, fun m => (hu m).mono ?_, he⟩
  · exact fun m hm => (Finset.mem_filter.mp hm).2
  · rw [constant, Nat.cast_mul, mul_assoc]
    gcongr
    exact Nat.sub_le ..

end Consecutive.WittGrid.Projection
end
end
end FileProj

-- Runs.ProjGrid
section FileProjGrid
section
noncomputable section

namespace Consecutive.WittGrid
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {ι K : Type} [Field K] {p m b C : ℕ} [Fact p.Prime]
  [CharP K p] [PerfectRing K p]
  {z : ι → Bool → W p (m+1) K} {f : WP Bool (m+1) K} {dx dy : ℝ}

namespace Projection

def cap (m a : ℕ) : ℕ := constant 2 (m+1) a

private theorem le_cap (m a : ℕ) :
    (OAI.NumberTheory.ABC.Zero.jump^[2])^[m] a ≤ cap m a := by
  unfold cap constant
  rw [Nat.add_sub_cancel, add_mul, one_mul]
  exact Nat.le_add_left ..

end Projection

theorem Witness.project {a k l : ℕ} (hf : Witness b C dx dy z f)
    (hC : C ≤ a) (hx : dx ≤ k * (a : ℝ)) (hy : dy ≤ l * (a : ℝ))
    (hp : Projection.cap m a < p) :
    ∃ (B : MvPolynomial Bool K) (S : Finset (Bool × Fin (m+1) →₀ ℕ))
      (u : (Bool × Fin (m+1) →₀ ℕ) → WP Bool (m+1) K),
      B ≠ 0 ∧ B.degreeOf false ≤ k * Projection.cap m a ∧
      B.degreeOf true ≤ l * Projection.cap m a ∧
      (∀ t ∈ S, weight (wt p) t ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ t, Deg (row p false) ((k : ℝ) * Projection.cap m a * (p : ℝ)^m) (u t)) ∧
      (∀ t, Deg (row p true) ((l : ℝ) * Projection.cap m a * (p : ℝ)^m) (u t)) ∧
      (∀ t, Deg (energy p) (Projection.cap m a * (p : ℝ)^m) (u t)) ∧
      (rename (fun i => (i, (0 : Fin (m+1)))) B) ^ (p ^ m) =
        ∑ t ∈ S, u t * invDeriv p t f := by
  let L : Bool → ℕ := fun i => if i then l else k
  have hd : Projection.Bounds p L (a * (p : ℝ)^m) f := by
    refine ⟨hf.en.mono (by gcongr), fun i => ?_⟩
    rw [← mul_assoc]
    cases i
    · exact hf.degX.mono (mul_le_mul_of_nonneg_right hx (by positivity))
    · exact hf.degY.mono (mul_le_mul_of_nonneg_right hy (by positivity))
  have hl := Projection.le_cap m a
  obtain ⟨B, S, u, hB, hb, ht, hu, he⟩ := Projection.projection (a := a)
    (by rw [Fintype.card_bool, Nat.add_sub_cancel]; exact hl.trans_lt hp) hf.ne hd
  rw [Fintype.card_bool] at hb ht hu
  rw [Nat.add_sub_cancel] at hb ht he
  refine ⟨B, S, u, hB, (hb false).trans (Nat.mul_le_mul_left k hl),
    (hb true).trans (Nat.mul_le_mul_left l hl), fun t h => (ht t h).trans ?_,
    fun t => ?_, fun t => ?_, fun t => (hu t).en, he⟩
  · rw [← mul_assoc, Nat.cast_add_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [mul_assoc]; exact (hu t).row false
  · rw [mul_assoc]; exact (hu t).row true

end Consecutive.WittGrid
end
end
end FileProjGrid

-- Runs.ProjCore
section FileProjCore
section
noncomputable section
namespace Consecutive.Detect

open Finset Real

variable {ι : Type*} [Fintype ι] {g M τ Δ R : ℝ}

theorem projected_weight_error (x : ι → ℤ) (n : ι → ℕ) (a : ι → ℝ)
    (ha : ∀ i, |log (x i) - a i * M| ≤ R) :
    |(∑ i, n i * log (x i)) - (∑ i, n i * a i) * M| ≤
      R * (∑ i, (n i : ℝ)) := by
  rw [sum_mul, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast, mul_comm R]
  exact mul_le_mul_of_nonneg_left (ha i) (Nat.cast_nonneg _)

theorem projected_core_error (x u : ι → ℤ) (n e : ι → ℕ) (a : ι → ℝ)
    (hx : ∀ i, x i ≠ 0) (hlarge : ∀ i, 2 * (e i + (n i : ℤ)) ≤ |x i|)
    (he : ∀ i, 2 * e i ≤ n i) (hu : ∀ i, |u i| ≤ e i)
    (hR : 0 ≤ R) (ha : ∀ i, |log (x i) - a i * M| ≤ R) (hτ : ∑ i, n i * a i = τ) :
    let target := ∏ i, raw (x i + u i) (n i)
    let common := ∏ i, core (x i) (n i) (e i)
    let err := (R + log 2) * ∑ i, (n i : ℝ)
    common ∣ target ∧ target ≠ 0 ∧ common ≠ 0 ∧
      |log target - τ * M| ≤ err ∧
      |log common - (τ - 2 * ∑ i, e i * a i) * M| ≤ err := by
  dsimp only
  obtain ⟨hd,ht,hc,hu',he'⟩ := target_and_core univ x u n e
    (fun i _ => hx i) (fun i _ => hlarge i) (fun i _ => he i) (fun i _ => hu i)
  have h₁ := projected_weight_error x n a ha
  rw [hτ] at h₁
  have h₂ := projected_weight_error x (fun i => n i - 2*e i) a ha
  simp only [Nat.cast_sub (he _), Nat.cast_mul, Nat.cast_ofNat, sub_mul, mul_assoc,
    sum_sub_distrib, ← mul_sum, hτ] at h₂
  have hl : R * ((∑ i, (n i : ℝ)) - 2 * ∑ i, (e i : ℝ)) ≤ R * ∑ i, (n i : ℝ) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hR
  rw [← sum_mul] at hu' he'
  refine ⟨hd,ht,hc,?_,?_⟩
  · exact (abs_sub_le _ _ _).trans ((add_le_add hu' h₁).trans (le_of_eq (by ring)))
  · rw [sub_mul τ, mul_assoc]
    exact (abs_sub_le _ _ _).trans ((add_le_add he' (h₂.trans hl)).trans (le_of_eq (by ring)))

theorem moving_core (x u : ι → ℤ) (n e : ι → ℕ) (a : ι → ℝ)
    (D : ℤ) (b : ℕ) (hD : D ≠ 0) (hΔ : b * log D = Δ * M) (hM : 0 ≤ M)
    (hx : ∀ i, x i ≠ 0) (hlarge : ∀ i, 2 * (e i + (n i : ℤ)) ≤ |x i|)
    (he : ∀ i, 2 * e i ≤ n i) (hu : ∀ i, |u i| ≤ e i)
    (hR : 0 ≤ R) (ha : ∀ i, |log (x i) - a i * M| ≤ R) (hτ : ∑ i, n i * a i = τ)
    (hsmall : 2 * ∑ i, e i * a i ≤ g/2)
    (herr : (R + log 2) * ∑ i, (n i : ℝ) ≤ g*M/2) :
    let target := ∏ i, raw (x i + u i) (n i)
    let common := ∏ i, core (x i) (n i) (e i)
    D^b * common ∣ D^b * target ∧ D^b * target ≠ 0 ∧ D^b * common ≠ 0 ∧
      log target ≤ τ * M + (R + log 2) * ∑ i, (n i : ℝ) ∧
      (Δ + τ - g) * M ≤ log (D^b * common : ℤ) := by
  dsimp only
  obtain ⟨hd,ht,hc,hu',he'⟩ := projected_core_error x u n e a hx hlarge he hu hR ha hτ
  refine ⟨mul_dvd_mul_left _ hd, mul_ne_zero (pow_ne_zero _ hD) ht,
    mul_ne_zero (pow_ne_zero _ hD) hc, ?_, ?_⟩
  · linarith only [(abs_le.mp hu').2]
  · rw [Int.cast_mul, Int.cast_pow, log_mul (pow_ne_zero _ (Int.cast_ne_zero.mpr hD))
      (Int.cast_ne_zero.mpr hc), log_pow, hΔ]
    linarith only [(abs_le.mp he').1, herr, mul_le_mul_of_nonneg_right hsmall hM]

end Consecutive.Detect
end
end
end FileProjCore

-- Runs.ProjBlocks
section FileProjBlocks
section
noncomputable section
namespace Consecutive.Detect.Blocks

open Polynomial

variable {K : Type*} [Field K] {B L P n : ℕ}

private theorem div_lt {f g : K[X]} (hg : g.degree = ↑(L*B))
    (hf : f.degree < ↑((L+1)*B)) : (f / g).degree < ↑B := by
  have hne : g ≠ 0 := degree_ne_bot.mp (by rw [hg]; exact WithBot.coe_ne_bot)
  by_cases h : g.degree ≤ f.degree
  · by_contra! hq
    rw [← degree_add_div hne h, hg, Nat.add_mul, one_mul, Nat.cast_add] at hf
    exact hf.not_ge (add_le_add le_rfl hq)
  · rw [(Polynomial.div_eq_zero_iff hne).mpr (lt_of_not_ge h)]
    simp

theorem by_blocks {A : Fin L → K[X]} (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (f : K[X]) (hf : f.degree < ↑(L * B)) :
    ∃ q : Fin L → K[X], f = ∑ i, q i * A i ∧ ∀ i, (q i).degree < ↑B := by
  induction L generalizing f with
  | zero =>
    have hz : f = 0 := by
      by_contra h
      rw [degree_eq_natDegree h] at hf
      simp at hf
    exact ⟨0, by simp [hz], fun i => Fin.elim0 i⟩
  | succ l ih =>
    let g := A (Fin.last l)
    have hg : g.degree = ↑(l*B) := hA (Fin.last l)
    have hne : g ≠ 0 := degree_ne_bot.mp (by rw [hg]; exact WithBot.coe_ne_bot)
    obtain ⟨q, hq, hb⟩ := ih (A := fun i : Fin l => A i.castSucc)
      (fun i => hA i.castSucc) (f % g) ((degree_mod_lt f hne).trans_eq hg)
    refine ⟨Fin.snoc q (f/g), ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hq]
      exact (EuclideanDomain.mod_add_div' f g).symm
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact div_lt hg hf
    · rw [Fin.snoc_castSucc]
      exact hb j

theorem power {A : Fin (L+1) → K[X]} (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hP : 0 < P) (hn : n < (L+1)*B*P) :
    ∃ q : Fin (L+1) → K[X],
      X ^ n = ∑ i, q i * (A i).comp (X ^ P) ∧
      ∀ i, (q i).degree < ↑(B*P) := by
  refine by_blocks (fun i => ?_) _ ?_
  · rw [degree_comp (by rw [degree_X_pow]; exact_mod_cast hP), degree_X_pow, hA i,
      ← Nat.cast_mul, mul_assoc]
  · rw [degree_X_pow, ← mul_assoc]
    exact_mod_cast hn

end Consecutive.Detect.Blocks
end
end
end FileProjBlocks

-- Runs.ProjDivide
section FileProjDivide
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {σ K β γ : Type*} [Field K] {p s m B L n : ℕ}
  {w : σ → ℝ}

namespace Decomp

variable [Fintype β] [Fintype γ] {U : β → WP σ s K} {V : γ → WP σ s K}
    {g h : WP σ s K} {d e u v : ℝ}

theorem mul (hg : Decomp p w d e U g) (hh : Decomp p w u v V h) :
    Decomp p w (d+u) (e+v) (fun i : β × γ => U i.1 * V i.2) (g*h) := by
  obtain ⟨a,rfl,ha,ha'⟩ := hg
  obtain ⟨b,rfl,hb,hb'⟩ := hh
  refine ⟨fun i => a i.1 * b i.2, ?_, fun i => (ha _).mul (hb _), fun i => (ha' _).mul (hb' _)⟩
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm ..

theorem mul_residual (hg : Decomp p w d e U g)
    (hh : Deg (scaledWt p w) u h) (he : Deg (energy p) v h) :
    Decomp p w (d+u) (e+v) U (g*h) := by
  obtain ⟨a,rfl,ha,ha'⟩ := hg
  refine ⟨fun i => a i * h, ?_, fun i => (ha i).mul hh, fun i => (ha' i).mul he⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_right_comm ..

end Decomp

def table (p m : ℕ) (x : σ) (A : Fin (L+1) → K[X]) (i : Fin (L+1)) :
    WP σ (m+1) K :=
  Polynomial.aeval (X (x,(0 : Fin (m+1))) ^ (p ^ m)) (A i)

theorem decomp_power (hp : 0 < p) (x : σ) (hw : 0 ≤ w x)
    {A : Fin (L+1) → K[X]} (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hn : n < (L+1)*B*p^m) :
    Decomp p w ((B : ℝ) * w x * (p : ℝ)^m) 0 (table p m x A)
      (X (x,(0 : Fin (m+1))) ^ n) := by
  obtain ⟨q,he,hq⟩ := Blocks.power hA (pow_pos hp m) hn
  let Z : WP σ (m+1) K := X (x,0)
  have hd (i) : (q i).natDegree ≤ B * p^m := by
    by_cases hz : q i = 0
    · simp [hz]
    exact ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr (hq i)).le
  refine ⟨fun i => Polynomial.aeval Z (q i), ?_, ?_, ?_⟩
  · have h := congrArg (Polynomial.aeval Z) he
    simpa only [map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_comp,
      table, Z] using h
  · intro i
    have hZ : Deg (scaledWt p w) (w x) Z := Deg.X (by simp [scaledWt, wt])
    simpa only [Nat.cast_mul, Nat.cast_pow, mul_right_comm (B : ℝ)] using
      deg_aeval hw hZ (hd i)
  · intro i
    have hZ : Deg (energy p) 0 Z := Deg.X (by simp [energy])
    simpa only [mul_zero] using deg_aeval le_rfl hZ (hd i)

end Consecutive.Detect
end
end
end FileProjDivide

-- Runs.ProjResidual
section FileProjResidual
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ K : Type*} [DecidableEq σ] [Field K] {p m : ℕ}
  {w : σ → ℝ} {x y : σ} {d e : ℝ}

def outside (x y : σ) (w : σ → ℝ) (i : σ) : ℝ :=
  if i = x ∨ i = y then 0 else w i

theorem outside_nonneg (x y : σ) (hw : ∀ i, 0 ≤ w i) :
    ∀ i, 0 ≤ outside x y w i := by
  intro i
  unfold outside
  split
  · exact le_rfl
  · exact hw _

def residual (x y : σ) (t : σ × Fin (m+1) →₀ ℕ) :=
  (t.erase (x,0)).erase (y,0)

theorem residual_le (x y : σ) (t : σ × Fin (m+1) →₀ ℕ) :
    residual x y t ≤ t := by
  intro i
  simp only [residual, Finsupp.erase_apply]
  split_ifs <;> simp

omit [DecidableEq σ] in
theorem monomial_residual (h : x ≠ y) (t : σ × Fin (m+1) →₀ ℕ) (c : K) :
    monomial t c =
      (X (x,(0 : Fin (m+1))) ^ (t (x,0)) * X (y,(0 : Fin (m+1))) ^ (t (y,0))) *
      monomial (residual x y t) c := by
  have hyx : (y,(0 : Fin (m+1))) ≠ (x,0) := by simp [Ne.symm h]
  rw [mul_assoc, ← monomial_single_add, ← monomial_single_add, residual,
    ← Finsupp.erase_ne (f := t) hyx, Finsupp.single_add_erase, Finsupp.single_add_erase]

theorem residual_cost (hw : ∀ i, 0 ≤ w i) {t : σ × Fin (m+1) →₀ ℕ}
    (hn : Finsupp.weight (energy p) t ≤ e)
    (hd : Finsupp.weight (scaledWt p (outside x y w)) t ≤ d) :
    Finsupp.weight (scaledWt p w) (residual x y t) ≤ d + e * max (w x) (w y) := by
  let M := max (w x) (w y)
  have hM : 0 ≤ M := le_trans (hw x) (le_max_left ..)
  let v : σ × Fin (m+1) → ℝ := scaledWt p (outside x y w) + M • energy p
  have he : Finsupp.weight (scaledWt p w) (residual x y t) ≤ Finsupp.weight v (residual x y t) := by
    apply Finset.sum_le_sum
    rintro ⟨i,j⟩ h
    apply nsmul_le_nsmul_right
    change w i * wt p (i,j) ≤ outside x y w i * wt p (i,j) + M * (j.val * wt p (i,j))
    unfold outside
    split
    next hi =>
      have hj : 1 ≤ j.val := by
        by_contra! h'
        have hz : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h'))
        subst j
        rcases hi with rfl|rfl <;> simp [residual] at h
      have hi' : w i ≤ M := by
        rcases hi with rfl|rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      rw [zero_mul, zero_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hi'.trans (le_mul_of_one_le_right hM (Nat.one_le_cast.mpr hj))) (wt_nonneg _ _)
    · exact le_add_of_nonneg_right (mul_nonneg hM
        (mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _ _)))
  refine he.trans ?_
  unfold v
  rw [weight_add, weight_smul, mul_comm e]
  have ht := residual_le x y t
  exact add_le_add ((weight_monotone (scaledWt_nonneg p (outside_nonneg x y hw)) ht).trans hd)
    (mul_le_mul_of_nonneg_left ((weight_monotone (energy_nonneg p) ht).trans hn) hM)

end Consecutive.Detect
end
end
end FileProjResidual

-- Runs.ProjDecomp
section FileProjDecomp
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {σ K : Type*} [DecidableEq σ] [Field K] {p m L J B B' : ℕ}
  {w : σ → ℝ} {x y : σ} {d e : ℝ}
  {A : Fin (L+1) → K[X]} {A' : Fin (J+1) → K[X]} {g : WP σ (m+1) K}

def tables (p m : ℕ) (x y : σ) (A : Fin (L+1) → K[X])
    (A' : Fin (J+1) → K[X]) (i : Fin (L+1) × Fin (J+1)) : WP σ (m+1) K :=
  table p m x A i.1 * table p m y A' i.2

theorem decomp_of_support (hp : 0 < p) (hxy : x ≠ y) (hw : ∀ i, 0 ≤ w i)
    (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hA' : ∀ i, (A' i).degree = ↑(i.val*B'))
    (hx : ∀ t ∈ g.support, t (x,0) < (L+1)*B*p^m)
    (hy : ∀ t ∈ g.support, t (y,0) < (J+1)*B'*p^m)
    (hd : Deg (scaledWt p (outside x y w)) (d * (p:ℝ)^m) g)
    (he : Deg (energy p) (e * (p:ℝ)^m) g) :
    Decomp p w ((B*w x + B'*w y + d + e*max (w x) (w y)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (tables p m x y A A') g := by
  rw [as_sum g]
  refine Decomp.sum fun t ht => ?_
  rw [monomial_residual hxy]
  have hr := residual_cost hw (he t ht) (hd t ht)
  have hr' := (weight_monotone (energy_nonneg p) (residual_le x y t)).trans (he t ht)
  have hx' := decomp_power hp x (hw _) hA (hx t ht)
  have hy' := decomp_power hp y (hw _) hA' (hy t ht)
  refine ((hx'.mul hy').mul_residual (Deg.monomial hr) (Deg.monomial hr')).mono ?_ ?_
  · exact le_of_eq (by ring)
  · simp

def onlyRow (x : σ) (i : σ) : ℝ := if i = x then 1 else 0

theorem slot_bound {a b : ℕ}
    (hx : Deg (scaledWt p (onlyRow x)) (a * (p:ℝ)^m) g)
    (h : a < b) (hp : 0 < p) (t) (ht : t ∈ g.support) :
    t (x,0) < b * p^m := by
  have he := (nsmul_le_weight (scaledWt_nonneg (v := onlyRow x) p
    (fun i => by simp [onlyRow]; split <;> simp)) t (x,0)).trans (hx t ht)
  have h' : t (x,0) ≤ a * p^m := by
    simpa only [nsmul_eq_mul, scaledWt, onlyRow, ite_true, wt, Fin.val_zero, pow_zero, mul_one,
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] using he
  exact h'.trans_lt (Nat.mul_lt_mul_of_pos_right h (pow_pos hp m))

theorem decomp_bases {nx ny : ℕ} (hp : 0 < p) (hxy : x ≠ y) (hw : ∀ i, 0 ≤ w i)
    (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hA' : ∀ i, (A' i).degree = ↑(i.val*B'))
    (hL : nx < (L+1)*B) (hJ : ny < (J+1)*B')
    (hx : Deg (scaledWt p (onlyRow x)) (nx * (p:ℝ)^m) g)
    (hy : Deg (scaledWt p (onlyRow y)) (ny * (p:ℝ)^m) g)
    (hd : Deg (scaledWt p (outside x y w)) (d * (p:ℝ)^m) g)
    (he : Deg (energy p) (e * (p:ℝ)^m) g) :
    Decomp p w ((B*w x + B'*w y + d + e*max (w x) (w y)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (tables p m x y A A') g :=
  decomp_of_support hp hxy hw hA hA' (slot_bound hx hL hp) (slot_bound hy hJ hp) hd he

end Consecutive.Detect
end
end
end FileProjDecomp
