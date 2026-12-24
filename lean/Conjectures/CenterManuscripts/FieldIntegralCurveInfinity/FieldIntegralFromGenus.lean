import Mathlib
import Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldMordellWeil
import Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldRankFromPlane
import Conjectures.CenterManuscripts.FieldSystemWitness

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §4, 53bd725dcc, paper/sections/classification.tex.
   Verified results used here
   * @wuumark, FieldSystemWitness, sub_a9bb17a58edb92226609f3f407965e60,
     finds a point for the singleton system on the smooth curve.
   * @yuukiyuri-code, FieldRankFromPlane, sub_28f1d173518b1a9eebd33ddb5ffb5c7e,
     computes the rank using the assumed plane existence decision.
   * @h1tz1yang, FieldMordellWeil, sub_7adbfdf9d3ade0d256606253c2345562,
     gives finite generation. This uses Michael Stoll's EllipticCurves,
     commit 2164fb57f067b75cd515029cddb2be50fd059983 (Apache-2.0). -/

namespace FGI

abbrev Coef := List ℚ
abbrev Curve := List (Coef × ℕ × ℕ)
abbrev Input := Coef × Curve
abbrev Model := Coef × Coef × Coef × Coef × Coef

theorem criterion (G : Type) [AddCommGroup G] [Module.Finite ℤ G] :
    Module.finrank ℤ G ≠ 0 ↔ Infinite G := by
  have h : Module.finrank ℤ G = 0 ↔ Finite G := by
    rw [Module.finrank_eq_zero_iff_isTorsion]
    refine ⟨Module.finite_of_fg_torsion G, ?_⟩
    intro hfin x
    have hn : (Nat.card G : ℤ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
    refine ⟨⟨(Nat.card G : ℤ), mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    change (Nat.card G : ℤ) • x = 0
    simpa only [natCast_zsmul] using (card_nsmul_eq_zero' (x := x))
  exact h.not.trans not_finite_iff_infinite

def pointed (w : Coef × List Curve →. Coef × Coef)
    (m : Coef × Curve × Coef × Coef →. Model) (r : Coef × Model → ℕ)
    (z : Input) : Part Bool :=
  (w (z.1,[z.2])).bind fun u =>
    (m (z.1,z.2,u)).map (fun t => decide (r (z.1,t) ≠ 0))

def test (d : Input → Bool) (tags : Input →. Bool × Bool)
    (one : Input →. Bool) (z : Input) : Part Bool :=
  cond (d z)
    ((tags z).bind fun b => cond b.1 (Part.some false) (cond b.2 (Part.some true) (one z)))
    (Part.some false)

def run (smooth : Input →. Curve) (answer : Input →. Bool) (z : Input) :=
  (smooth z).bind fun q => answer (z.1,q)

open Computable

theorem pointedP {w : Coef × List Curve →. Coef × Coef}
    {m : Coef × Curve × Coef × Coef →. Model} {r : Coef × Model → ℕ}
    (cw : Partrec w) (cm : Partrec m) (cr : Computable r) :
    Partrec (pointed w m r) := by
  have ask : Partrec (fun z : Input => w (z.1,[z.2])) :=
    cw.comp (fst.pair (Primrec.list_cons.to_comp.comp snd (const [])))
  have build : Partrec (fun z : Input × (Coef × Coef) => m (z.1.1,z.1.2,z.2)) :=
    cm.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  have nz : Computable (fun n : ℕ => decide (n ≠ 0)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide.to_comp
  exact ask.bind (build.map (nz.comp (cr.comp
    ((fst.comp (fst.comp fst)).pair snd))).to₂).to₂

theorem testP {d : Input → Bool} {tags : Input →. Bool × Bool}
    {one : Input →. Bool} (cd : Computable d) (ct : Partrec tags) (co : Partrec one) :
    Partrec (test d tags one) := by
  have inner : Partrec (fun z : Input × (Bool × Bool) =>
      cond z.2.1 (Part.some false) (cond z.2.2 (Part.some true) (one z.1))) :=
    Partrec.cond (fst.comp snd) (const false).partrec
      (Partrec.cond (snd.comp snd) (const true).partrec (co.comp fst))
  exact Partrec.cond cd (ct.bind inner.to₂) (const false).partrec

theorem runP {smooth : Input →. Curve} {answer : Input →. Bool}
    (cs : Partrec smooth) (ca : Partrec answer) : Partrec (run smooth answer) :=
  cs.bind (ca.comp ((fst.comp fst).pair snd)).to₂

theorem test_spec {d : Input → Bool} {tags : Input →. Bool × Bool} {one : Input →. Bool}
    {z : Input} {N H P I : Prop} (hd : d z = true ↔ N)
    (ht : ∃ b ∈ tags z, (b.1 = true ↔ H) ∧ (b.2 = true ↔ P))
    (hn : I → N) (hh : H → ¬ I) (hp : P → N → I)
    (ho : N → ¬ H → ¬ P → ∃ b ∈ one z, (b = true ↔ I)) :
    ∃ b ∈ test d tags one z, (b = true ↔ I) := by
  unfold test
  cases he : d z with
  | false =>
    refine ⟨false, Part.mem_some _, ?_⟩
    simp [show ¬ I from fun hi => Bool.false_ne_true (he.symm.trans (hd.mpr (hn hi)))]
  | true =>
    simp only [cond_true]
    have ne := hd.mp he
    obtain ⟨b, hb, h₁, h₂⟩ := ht
    suffices ∃ v ∈ cond b.1 (Part.some false) (cond b.2 (Part.some true) (one z)),
        (v = true ↔ I) by
      obtain ⟨v, hv, spec⟩ := this
      exact ⟨v, Part.mem_bind_iff.mpr ⟨b, hb, hv⟩, spec⟩
    cases h₁' : b.1 with
    | true =>
      exact ⟨false, Part.mem_some _, by simp [hh (h₁.mp h₁')]⟩
    | false =>
      cases h₂' : b.2 with
      | true => exact ⟨true, Part.mem_some _, by simp [hp (h₂.mp h₂') ne]⟩
      | false =>
        exact ho ne
          (fun h => Bool.false_ne_true (h₁'.symm.trans (h₁.mpr h)))
          (fun h => Bool.false_ne_true (h₂'.symm.trans (h₂.mpr h)))

end FGI

theorem Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldIntegralFromGenus : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); (D) → (∃ f : A × P →. P, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ∃ q ∈ f (l,p), Abs a q ∧ Sm a q ∧ ((Z a p).Infinite ↔ (Z a q).Infinite)) → (∃ g : A × P →. (Bool × Bool), Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → ∃ v ∈ g (l,p), (v.1 = true ↔ Hi a p) ∧ (v.2 = true ↔ Par a p)) → (∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → Hi a p → (Z a p).Finite) → (∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → Par a p → (Z a p).Nonempty → (Z a p).Infinite) → (∃ f : A × P × A × A →. (A × A × A × A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → ¬ Hi a p → ¬ Par a p → ∀ x y : A, (val a x,val a y) ∈ Z a p → ∃ t ∈ f (l,p,x,y), let E : WeierstrassCurve K := ⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩; E.IsElliptic ∧ ((Z a p).Infinite ↔ Infinite E.toAffine.Point)) → (∃ f : A × P →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) h) → ∃ b ∈ f (l,p), (b = true ↔ (Z a p).Infinite))) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi D oracle
  rintro ⟨smooth, cs, hs⟩ ⟨tags, ct, ht⟩ high rational ⟨model, cm, hm⟩
  obtain ⟨rank, cr, hr⟩ := Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldRankFromPlane oracle
  obtain ⟨w, cw, hw⟩ := Conjectures.CenterManuscripts.FieldSystemWitness
  obtain ⟨d, cd, hd⟩ := oracle
  refine ⟨_, FGI.runP cs (FGI.testP cd ct (FGI.pointedP cw cm cr)), ?_⟩
  intro K _ _ a l hl p _ h
  obtain ⟨q, hq, aq, sq, eq⟩ := hs K a l hl p h
  have result : ∃ b ∈ FGI.test d tags (FGI.pointed w model rank) (l,q),
      (b = true ↔ (Z a q).Infinite) := by
    refine FGI.test_spec (hd K a l hl q) (ht K a l hl q aq sq) (fun hi => hi.nonempty)
      (fun hh hi => hi (high K a l hl q aq sq hh)) (rational K a l hl q aq sq) ?_
    intro ne nh np
    have ne' : {u : K × K | ∀ p ∈ [q], u ∈ Z a p}.Nonempty := by simpa using ne
    obtain ⟨⟨x,y⟩, hxy, hroot⟩ := hw K a l hl [q] ne'
    have root : (val a x, val a y) ∈ Z a q := hroot q (by simp)
    obtain ⟨⟨c₁,c₂,c₃,c₄,c₆⟩, he, ell, equiv⟩ := hm K a l hl q aq sq nh np x y root
    let E : WeierstrassCurve K := ⟨val a c₁,val a c₂,val a c₃,val a c₄,val a c₆⟩
    have hE : E.IsElliptic := ell
    have fg : Module.Finite ℤ E.toAffine.Point :=
      Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldMordellWeil K E
    have rk : rank (l,c₁,c₂,c₃,c₄,c₆) = Module.finrank ℤ E.toAffine.Point :=
      hr K a l hl c₁ c₂ c₃ c₄ c₆
    unfold FGI.pointed
    refine ⟨decide (rank (l,c₁,c₂,c₃,c₄,c₆) ≠ 0), Part.mem_bind_iff.mpr
      ⟨_, hxy, (Part.mem_map_iff _).mpr ⟨_, he, rfl⟩⟩, ?_⟩
    rw [decide_eq_true_iff, rk, FGI.criterion]
    exact equiv.symm
  obtain ⟨b, hb, ans⟩ := result
  unfold FGI.run
  exact ⟨b, Part.mem_bind_iff.mpr ⟨q, hq, hb⟩, ans.trans eq.symm⟩
