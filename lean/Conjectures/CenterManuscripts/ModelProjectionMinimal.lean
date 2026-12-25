import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation

/-!
The verified ModelProjectionEquation library supplies the generic equation
and the openness of its degree. Here we prove openness of *absence* of
smaller relations by elimination on functions, uniformly even on an
infinite sample space. No genus hypothesis is needed.
-/

noncomputable section

namespace ProjectionMinors

open MvPolynomial
open Conjectures.CenterManuscripts.ModelProjectionEquation

variable {K V σ : Type} [Field K] {n : ℕ}

def FreeAt (q : Fin n → V → MvPolynomial σ K) (x : σ → K) : Prop :=
  ∀ c : Fin n → K, (∀ u, ∑ i, c i * eval x (q i u) = 0) → ∀ i, c i = 0

/-- Successive sample pivots find a principal open preserving rank. -/
theorem pivot (q : Fin n → V → MvPolynomial σ K) {x : σ → K} (h : FreeAt q x) :
    ∃ b : MvPolynomial σ K, eval x b ≠ 0 ∧ ∀ y, eval y b ≠ 0 → FreeAt q y := by
  classical
  induction n with
  | zero =>
    exact ⟨1, by simp, fun _ _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ : ∃ v, eval x (q 0 v) ≠ 0 := by
      by_contra! hz
      have ht := h (fun i => if i = 0 then 1 else 0) (by intro u; simp [hz]) 0
      simp at ht
    let r (i : Fin n) (u : V) := q 0 v * q i.succ u - q 0 u * q i.succ v
    have reduce (y : σ → K) (c : Fin n → K) (u : V) :
        ∑ i, c i * eval y (r i u) =
          eval y (q 0 v) * (∑ i, c i * eval y (q i.succ u)) -
          eval y (q 0 u) * (∑ i, c i * eval y (q i.succ v)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [r, map_sub, map_mul]
      ring
    have hr : FreeAt r x := by
      intro c hc i
      let a := ∑ j, c j * eval x (q j.succ v)
      let d : Fin (n+1) → K := Fin.cons (-a) (fun j => eval x (q 0 v) * c j)
      have hd (u : V) : ∑ j, d j * eval x (q j u) = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [d, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
        have he := hc u
        rw [reduce] at he
        dsimp only [a]
        linear_combination he
      have hi := h d hd i.succ
      simp only [d, Fin.cons_succ] at hi
      exact (mul_eq_zero.mp hi).resolve_left hv
    obtain ⟨b,hb,H⟩ := ih r hr
    refine ⟨q 0 v * b, by rw [map_mul]; exact mul_ne_zero hv hb, ?_⟩
    intro y hy c hc
    rw [map_mul] at hy
    obtain ⟨hp,ht⟩ := mul_ne_zero_iff.mp hy
    have tail (u : V) : ∑ i : Fin n, c i.succ * eval y (q i.succ u) =
        -(c 0 * eval y (q 0 u)) := by
      have hu := hc u
      rw [Fin.sum_univ_succ] at hu
      linear_combination hu
    have hm (i : Fin n) : c i.succ = 0 := by
      apply H y ht (fun j => c j.succ) _ i
      intro u
      rw [reduce, tail, tail]
      ring
    intro i
    refine Fin.cases ?_ hm i
    have hz := hc v
    rw [Fin.sum_univ_succ] at hz
    simpa [hm, hp] using hz


/-- A plane family with no low-degree identities at one parameter retains this
property over a principal open. This does not assume the samples are finite. -/
theorem stable (N : ℕ) (p : V → Fin 2 → MvPolynomial σ K) {x : σ → K}
    (atX : ∀ h : MvPolynomial (Fin 2) K, h.totalDegree ≤ N →
      (∀ u, aeval (fun i => eval x (p u i)) h = 0) → h = 0) :
    ∃ b : MvPolynomial σ K, b ≠ 0 ∧ ∀ y, eval y b ≠ 0 →
      ∀ h : MvPolynomial (Fin 2) K, h.totalDegree ≤ N →
      (∀ u, aeval (fun i => eval y (p u i)) h = 0) → h = 0 := by
  classical
  let E := restrictTotalDegree (Fin 2) K N
  let d := Module.finrank K E
  let e := Module.finBasis K E
  let q (i : Fin d) (u : V) := aeval (p u) (e i).val
  let ev (y : σ → K) (u : V) := aeval (R := K) (fun i => eval y (p u i))
  have spec (y : σ → K) (c : Fin d → K) (u : V) :
      ev y u (↑(∑ i, c i • e i : E)) = ∑ i, c i * eval y (q i u) := by
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul]
    exact congrArg (c i * ·) (comp_aeval_apply (p u) (aeval y) (e i).val).symm
  have hfree : FreeAt q x := by
    intro c hc
    apply (Fintype.linearIndependent_iff.mp e.linearIndependent) c
    apply Subtype.ext
    apply atX _ ((mem_restrictTotalDegree _ _ _).mp (∑ i, c i • e i : E).property)
    intro u
    exact (spec x c u).trans (hc u)
  obtain ⟨b, hb, hby⟩ := pivot q hfree
  refine ⟨b, fun hz => hb (hz ▸ map_zero _), ?_⟩
  intro y hy h hh h0
  let w : E := ⟨h, (mem_restrictTotalDegree _ _ _).mpr hh⟩
  have hw := e.sum_repr w
  have hz (i : Fin d) : (e.repr w) i = 0 := by
    apply hby y hy (fun i => (e.repr w) i) _ i
    intro u
    rw [← spec, hw]
    exact h0 u
  change w.val = 0
  have hw0 : w = 0 := by rw [← hw]; simp [hz]
  rw [hw0]
  rfl


lemma vanishes_open (cd : CurveData) (h : MvPolynomial (Fin 2) KQ)
    (h0 : ∀ u : cd.V, aeval ![u.val.1, u.val.2] h = 0) : fE KQ cd.l ∣ h := by
  let I := Ideal.span {fE KQ cd.l}
  have hp := cd.hl_absq.prime
  have hi : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hd : fE KQ cd.l ∣ fE KQ cd.D * h := by
    rw [← Ideal.mem_span_singleton]
    change _ ∈ I
    rw [← hi.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := KQ), mem_vanishingIdeal_iff]
    intro u hu
    have hl := mem_zeroLocus_iff.mp hu _ (Ideal.subset_span (Set.mem_singleton (fE KQ cd.l)))
    have H : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
    have hev (a : AList) : evK a (u 0,u 1) = aeval u (fE KQ a) := by
      rw [evK_eq_eval_fE, aeval_eq_eval]; exact congrArg (fun v => eval v (fE KQ a)) H
    rw [map_mul]
    by_cases hz : evK cd.D (u 0, u 1) = 0
    · rw [← hev, hz, zero_mul]
    · let v : cd.V := ⟨(u 0,u 1), (hev _).trans hl, hz⟩
      have ht : aeval ![u 0,u 1] h = 0 := h0 v
      rw [H] at ht
      rw [ht, mul_zero]
  exact (hp.dvd_or_dvd hd).resolve_left cd.fK_not_dvd_D

lemma original (cd : CurveData) (h : MvPolynomial (Fin 2) KQ)
    (hh : h.totalDegree ≤ cd.n - 1)
    (h0 : ∀ u : cd.V, aeval ![u.val.1, u.val.2] h = 0) : h = 0 := by
  obtain ⟨g,rfl⟩ := vanishes_open cd h h0
  by_cases hg : g = 0
  · rw [hg,mul_zero]
  rw [totalDegree_mul_of_isDomain cd.hl_absq.ne_zero hg, CurveData.totalDegree_fE] at hh
  have hn := cd.n_pos
  change cd.n + g.totalDegree ≤ cd.n - 1 at hh
  omega

variable (cd : CurveData)

def family (u : cd.V) : Fin 2 → MvPolynomial (Fin cd.m) KQ :=
  ![∑ i : Fin cd.n, X (Fin.castAdd cd.n i) * C (cd.sec i u),
    ∑ i : Fin cd.n, X (Fin.natAdd cd.n i) * C (cd.sec i u)]

def sample (x : Fin cd.m → KQ) (u : cd.V) : Fin 2 → KQ :=
  ![∑ i : Fin cd.n, x (Fin.castAdd cd.n i) * cd.sec i u,
    ∑ i : Fin cd.n, x (Fin.natAdd cd.n i) * cd.sec i u]

lemma specialize (x : Fin cd.m → KQ) (u : cd.V) :
    (fun i => eval x (family cd u i)) = sample cd x u := by
  ext i
  fin_cases i <;> simp [sample, family]

lemma minimal_open : ∃ a : cd.R, a ≠ 0 ∧ ∀ y : Fin cd.m → ℚ, eval y a ≠ 0 →
    ∀ h : MvPolynomial (Fin 2) KQ, h.totalDegree < cd.n →
    (∀ u, aeval (sample cd (fun i => algebraMap ℚ KQ (y i)) u) h = 0) → h = 0 := by
  let x : Fin cd.m → KQ := Fin.addCases (fun i => if i = cd.ix then 1 else 0)
    (fun i => if i = cd.iy then 1 else 0)
  have right (u : cd.V) : sample cd x u = ![u.val.1,u.val.2] := by
    ext i
    simp only [sample, x, Fin.addCases_left, Fin.addCases_right]
    fin_cases i <;> simp [cd.sec_ix, cd.sec_iy]
  have base (h : MvPolynomial (Fin 2) KQ) (hh : h.totalDegree ≤ cd.n-1)
      (z : ∀ u, aeval (fun i => eval x (family cd u i)) h = 0) : h = 0 := by
    apply original cd h hh
    intro u
    rw [← right, ← specialize]
    exact z _
  obtain ⟨b,hb,hB⟩ := stable _ (family cd) base
  obtain ⟨a,ha,H⟩ := exists_nonzero_rat_of_mvPoly_K b hb
  refine ⟨a,ha,?_⟩
  intro y hy h hh hz
  apply hB _ (H y hy) h (by omega)
  intro u
  rw [specialize]
  exact hz _

end ProjectionMinors
end

open ProjectionMinors Conjectures.CenterManuscripts.ModelProjectionEquation

theorem Conjectures.CenterManuscripts.ModelProjectionMinimal : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let K := AlgebraicClosure ℚ; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); ∀ l, absq l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∃ (g : MvPolynomial (Fin 2) R) (b : R), ((MvPolynomial.map (algebraMap R F) g).totalDegree = n ∧ ∀ (x : Fin m → ℚ) (u : V), let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; MvPolynomial.aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) ∧ b ≠ 0 ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 → let f := fun u : V => let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; ![y,z]; (MvPolynomial.map (MvPolynomial.eval x) g).totalDegree = n ∧ ∀ h : MvPolynomial (Fin 2) K, h.totalDegree < n → (∀ u : V, MvPolynomial.aeval (f u) h = 0) → h = 0) := by
  classical
  intro poly _ absq K M ev U act _ l hl n A D r V s h m R F
  let cd : CurveData := ⟨l,D,r,hl,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  obtain ⟨data⟩ := cd.exists_integral_model_data
  obtain ⟨a,ha,hmin⟩ := minimal_open cd
  obtain ⟨b,hb,hdeg⟩ := open_abs_irred cd.n_pos data.g data.hg_deg data.hg_irrL
  have hab : a*b ≠ 0 := mul_ne_zero ha hb
  have both (x : Fin cd.m → ℚ) (hx : MvPolynomial.eval x (a*b) ≠ 0) :
      MvPolynomial.eval x a ≠ 0 ∧ MvPolynomial.eval x b ≠ 0 := by
    rw [map_mul] at hx
    exact mul_ne_zero_iff.mp hx
  refine ⟨data.g, a*b, ⟨data.hg_deg, data.hvanish⟩, hab, ?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := both x hx
  exact ⟨(hdeg x h₂).1,hmin x h₁⟩
