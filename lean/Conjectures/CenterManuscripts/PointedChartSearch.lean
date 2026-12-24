import Mathlib

namespace ChartPromise
open Computable

/-- Search an arbitrary encodable witness type. All queries must halt
    on the requested input, with no assumption on other inputs. -/
theorem witness {U V : Type} [Primcodable U] [Primcodable V] [Inhabited V]
    {q : U → V →. Bool} (hq : Partrec₂ q) :
    ∃ s : U →. V, Partrec s ∧ ∀ u (P : V → Prop),
      (∀ v, ∃ b ∈ q u v, b = true ↔ P v) →
      (∃ v, P v) → ∃ v ∈ s u, P v := by
  let d := fun n => (Encodable.decode (α := V) n).getD default
  have cd : Computable d := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have cp : Partrec₂ (fun u n => q u (d n)) := (hq.comp fst (cd.comp snd)).to₂
  refine ⟨fun u => (Nat.rfind (fun n => q u (d n))).map d,
    (Partrec.rfind cp).map (cd.comp snd).to₂,?_⟩
  rintro u P spec ⟨v,hv⟩
  have dom : (Nat.rfind (fun n => q u (d n))).Dom := by
    apply Nat.rfind_dom.mpr
    refine ⟨Encodable.encode v,?_,?_⟩
    · obtain ⟨b,hb,h⟩ := spec v
      simpa [d,h.mpr hv] using hb
    intro m _
    obtain ⟨b,hb,_⟩ := spec (d m)
    exact hb.fst
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨b,hb,e⟩ := spec (d n)
  exact ⟨d n,Part.mem_map d hn,e.mp (Part.mem_unique hb (Nat.rfind_spec hn))⟩


end ChartPromise


open Computable
theorem Conjectures.CenterManuscripts.PointedChartSearch : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let T := A × A × A × A × A; let B := P × P × P; let W := T × B × B; let curve := fun {K : Type} [Field K] [NumberField K] (a : K) (t : T) => (⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩ : WeierstrassCurve K); let ok := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (w : W) => let L := AlgebraicClosure K; let e := curve a w.1; let ev := fun (q : P) (z : L × L) => MvPolynomial.eval ![z.1,z.2] (MvPolynomial.map (algebraMap K L) (H a q)); let loc := fun (r : B) (z : L × L) => ev r.2.2 z ≠ 0; let act := fun (r : B) (z : L × L) => (ev r.1 z / ev r.2.2 z,ev r.2.1 z / ev r.2.2 z); let U := {z : L × L | ev p z = 0 ∧ loc w.2.1 z}; let V := {z : L × L | (e.map (algebraMap K L)).toAffine.Equation z.1 z.2 ∧ loc w.2.2 z}; e.IsElliptic ∧ U.Nonempty ∧ V.Nonempty ∧ (∀ z ∈ U, act w.2.1 z ∈ V ∧ act w.2.2 (act w.2.1 z) = z) ∧ (∀ z ∈ V, act w.2.2 z ∈ U ∧ act w.2.1 (act w.2.2 z) = z); (∃ v : A × P × W →. Bool, Partrec v ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (p : P) (w : W), ∃ b ∈ v (l,p,w), (b = true ↔ ok a p w)) → (∃ g : A × P →. W, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (∃ w : W, ok a p w) → ∃ w ∈ g (l,p), ok a p w)) := by
  intro A P pol valid val Z H Abs T B W curve ok hv
  obtain ⟨v,cv,hv⟩ := hv
  have c : Partrec₂ (fun u : A × P => fun w : W => v (u.1,u.2,w)) :=
    (cv.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂
  obtain ⟨g,cg,hg⟩ := ChartPromise.witness c
  refine ⟨g,cg,?_⟩
  intro K _ _ a l hl p hw
  exact hg (l,p) (ok a p) (fun w => hv K a l hl p w) hw
