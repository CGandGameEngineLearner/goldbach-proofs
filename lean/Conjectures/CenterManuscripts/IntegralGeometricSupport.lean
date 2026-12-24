import Mathlib
import Conjectures.CenterManuscripts.FieldFactorLoci
import Conjectures.CenterManuscripts.FieldGeometricFactorTest
import Conjectures.CenterManuscripts.IntegralSplitExceptions

/- SPDX-License-Identifier: Apache-2.0 -/

namespace GeoSupport
open MvPolynomial
open FieldSysCommon (A P pol val)
open FactorRepeat (budget keep sweep run solve)
noncomputable section

private lemma budgetP : Primrec budget :=
  Primrec.list_sum (Primrec.list_map Primrec.id
    (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂)

private lemma keepP : Primrec₂ keep :=
  (Primrec.cond (Primrec.list_any Primrec.snd
      (Primrec.eq.decide.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂)
    (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) Primrec.snd).to₂

private lemma solveP {step : A × P →. List P} (cs : Partrec step) : Partrec (solve step) := by
  let D := (A × List P) × ℕ × List P
  let p := fun t : D => t.1.2.getD t.2.1 []
  have cp : Computable p := (Primrec.list_getD []).to_comp.comp
    (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have body : Partrec (fun t : D =>
      (step (t.1.1, p t)).map fun w => t.2.2 ++ keep (p t) w) :=
    (cs.comp ((Computable.fst.comp Computable.fst).pair cp)).map
      (Computable.list_append.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (keepP.to_comp.comp (cp.comp Computable.fst) Computable.snd)).to₂
  have pass : Partrec (fun t : A × List P => sweep step t.1 t.2 t.2.length) :=
    Partrec.nat_rec (Computable.list_length.comp Computable.snd)
      (Partrec.const' (Part.some [])) body.to₂
  exact Partrec.nat_rec (Primrec.succ.to_comp.comp (budgetP.to_comp.comp Computable.snd))
    (Computable.list_cons.comp Computable.snd (Computable.const [])).partrec
    (pass.comp ((Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd))).to₂

private def H {K : Type} [Field K] [NumberField K] (a : K) (p : P) : MvPolynomial (Fin 2) K :=
  (p.map (fun t => C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2)).sum

private lemma degree_bound {K : Type} [Field K] [NumberField K] (a : K) (p : P) :
    (H a p).totalDegree ≤ budget p := by
  induction p with
  | nil => simp [H, budget]
  | cons t ps ih =>
    simp only [H, budget, List.map_cons, List.sum_cons] at ih ⊢
    refine (totalDegree_add _ _).trans (max_le ?_ (ih.trans (Nat.le_add_left _ _)))
    refine ((totalDegree_mul _ _).trans ?_).trans (Nat.le_add_right _ _)
    refine Nat.add_le_add ?_ ?_
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    · exact (totalDegree_pow _ _).trans (by simp [totalDegree_X])

private def region {K : Type} [Field K] (Z : P → Set (K × K)) (w : List P) : Set (K × K) :=
  ⋃ q ∈ w.toFinset, Z q

private lemma region_append {K : Type} [Field K] (Z : P → Set (K × K)) (u v : List P) :
    region Z (u ++ v) = region Z u ∪ region Z v := by
  ext x
  simp [region, or_and_right, exists_or]

private def good {K : Type} [Field K] [NumberField K]
    (step : A × P →. List P) (l : A) (a : K) (root : P) (k : ℕ) (p : P) : Prop :=
  H a p ≠ 0 ∧ H a p ∣ H a root ∧
    ((Irreducible (H a p) ∧ ∃ w ∈ step (l, p), p ∈ w) ∨ (H a p).totalDegree < k)

private lemma advance {K : Type} [Field K] [NumberField K]
    (step : A × P →. List P) (l : A) (a : K) (Z : P → Set (K × K))
    (hs : ∀ p : P, H a p ≠ 0 → ∃ w ∈ step (l, p),
      (∀ q ∈ w, H a q ≠ 0 ∧ H a q ∣ H a p ∧
        (q = p ∧ Irreducible (H a q) ∨ (H a q).totalDegree < (H a p).totalDegree)) ∧
      Z p = region Z w)
    (root : P) (k : ℕ) (p : P) (hp : good step l a root (k + 1) p) :
    ∃ w ∈ step (l, p), (∀ q ∈ keep p w, good step l a root k q) ∧
      Z p = region Z (keep p w) := by
  obtain ⟨w, hw, hwq, hz⟩ := hs p hp.1
  refine ⟨w, hw, ?_⟩
  by_cases hm : p ∈ w
  · have eq : keep p w = [p] := by simp [keep, hm]
    rw [eq]
    have ir := ((hwq p hm).2.2.resolve_right (lt_irrefl _)).2
    have g : good step l a root k p := ⟨hp.1, hp.2.1, .inl ⟨ir, w, hw, hm⟩⟩
    simp [g, region]
  · have eq : keep p w = w := by simp [keep, hm]
    rw [eq]
    refine ⟨fun q hq => ?_, hz⟩
    obtain ⟨ne, hdvd, dec⟩ := hwq q hq
    have lt := dec.resolve_left (fun e => hm (e.1 ▸ hq))
    rcases hp.2.2 with ⟨_, v, hv, hv'⟩ | le
    · exact (hm (Part.mem_unique hv hw ▸ hv')).elim
    · exact ⟨ne, hdvd.trans hp.2.1, .inr (by omega)⟩

private lemma sweep_ok {K : Type} [Field K] [NumberField K]
    (step : A × P →. List P) (l : A) (a : K) (Z : P → Set (K × K))
    (hs : ∀ p : P, H a p ≠ 0 → ∃ w ∈ step (l, p),
      (∀ q ∈ w, H a q ≠ 0 ∧ H a q ∣ H a p ∧
        (q = p ∧ Irreducible (H a q) ∨ (H a q).totalDegree < (H a p).totalDegree)) ∧
      Z p = region Z w)
    (root : P) (k : ℕ) (v : List P) (hv : ∀ p ∈ v, good step l a root (k + 1) p)
    (i : ℕ) (hi : i ≤ v.length) :
    ∃ w ∈ sweep step l v i, (∀ q ∈ w, good step l a root k q) ∧
      region Z (v.take i) = region Z w := by
  induction i with
  | zero => exact ⟨[], Part.mem_some _, by simp [region]⟩
  | succ i ih =>
    have hlt : i < v.length := hi
    obtain ⟨z, hz, hg, he⟩ := ih hlt.le
    obtain ⟨w, hw, hwg, hwe⟩ := advance step l a Z hs root k v[i] (hv _ (List.getElem_mem hlt))
    have hget : v.getD i [] = v[i] := List.getD_eq_getElem _ _ hlt
    refine ⟨z ++ keep v[i] w, Part.mem_bind_iff.mpr
      ⟨z, hz, (Part.mem_map_iff _).mpr ⟨w, by rwa [hget], by rw [hget]⟩⟩, ?_, ?_⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (hg q) (hwg q)
    · rw [List.take_succ_eq_append_getElem hlt, region_append, region_append, he]
      have eq : region Z [v[i]] = Z v[i] := by simp [region]
      rw [eq, hwe]

private lemma run_ok {K : Type} [Field K] [NumberField K]
    (step : A × P →. List P) (l : A) (a : K) (Z : P → Set (K × K))
    (hs : ∀ p : P, H a p ≠ 0 → ∃ w ∈ step (l, p),
      (∀ q ∈ w, H a q ≠ 0 ∧ H a q ∣ H a p ∧
        (q = p ∧ Irreducible (H a q) ∨ (H a q).totalDegree < (H a p).totalDegree)) ∧
      Z p = region Z w)
    (p : P) (hp : H a p ≠ 0) (i k : ℕ) (hd : (H a p).totalDegree < k + i) :
    ∃ w ∈ run step l p i, (∀ q ∈ w, good step l a p k q) ∧ Z p = region Z w := by
  induction i generalizing k with
  | zero =>
    have g : good step l a p k p := ⟨hp, dvd_rfl, .inr (by simpa using hd)⟩
    exact ⟨[p], Part.mem_some _, by simp [g, region]⟩
  | succ i ih =>
    obtain ⟨v, hv, hg, he⟩ := ih (k + 1) (by omega)
    obtain ⟨w, hw, hwg, hwe⟩ := sweep_ok step l a Z hs p k v hg v.length le_rfl
    rw [List.take_length] at hwe
    exact ⟨w, Part.mem_bind hv hw, hwg, he.trans hwe⟩

private lemma chooseStep_dvd {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (p : P) (w : FactorStep.Table)
    (full : ∀ q r : MvPolynomial (Fin 2) K,
      ((q, r) ∈ w.map (fun t => (FactorSystem.H a t.1, FactorSystem.H a t.2)) ↔
        q * r = FactorSystem.H a p ∧ ∃ m, q.coeff m = 1))
    (q : P) (hq : q ∈ FactorStep.chooseStep (l, p) w) :
    H a q ∣ H a p := by
  have heq (t : P) : FactorSystem.H a t = H a t := FactorSystem.H_eq a t
  unfold FactorStep.chooseStep at hq
  by_cases hc : FactorStep.flat l p = true
  · simp [hc] at hq
  · rw [Bool.eq_false_iff.mpr hc, Bool.cond_false] at hq
    rcases FactorStep.alternatives l p w with ⟨e, _⟩ | ⟨t, ht, _, _, e⟩
    · rw [e] at hq
      have : q = p := List.mem_singleton.mp hq
      subst this
      exact dvd_rfl
    · rw [e] at hq
      have hprod : FactorSystem.H a t.1 * FactorSystem.H a t.2 = FactorSystem.H a p :=
        ((full _ _).mp (List.mem_map.mpr ⟨t, ht, rfl⟩)).1
      rw [heq, heq, heq] at hprod
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨H a t.2, hprod.symm⟩
      · have : q = t.2 := List.mem_singleton.mp hq'
        subst this
        exact ⟨H a t.1, by rw [mul_comm]; exact hprod.symm⟩

private lemma factor_dvd :
    ∃ F : A × P →. List P, Partrec F ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A),
        (minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤) →
        ∀ p : P, H a p ≠ 0 →
        ∃ w ∈ F (l, p),
          (∀ q ∈ w, Irreducible (H a q) ∧ H a q ∣ H a p) ∧
          {u : K × K | (p.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0} =
            ⋃ q ∈ w.toFinset, {u : K × K | (q.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0} := by
  classical
  obtain ⟨f, cf, ok⟩ := Conjectures.CenterManuscripts.FieldZeroDimensionalList
  let step : A × P →. List P := FactorStep.step (FactorSystem.make f)
  have cs : Partrec step := FactorStep.stepP (FactorSystem.makeP cf)
  refine ⟨solve step, solveP cs, ?_⟩
  intro K _ _ a l hl p hp
  let Z : P → Set (K × K) := fun t =>
    {u : K × K | (t.map (fun j => val a j.1 * u.1 ^ j.2.1 * u.2 ^ j.2.2)).sum = 0}
  have hstep : ∀ p' : P, H a p' ≠ 0 → ∃ w ∈ step (l, p'),
      (∀ q ∈ w, H a q ≠ 0 ∧ H a q ∣ H a p' ∧
        (q = p' ∧ Irreducible (H a q) ∨ (H a q).totalDegree < (H a p').totalDegree)) ∧
      Z p' = region Z w := by
    intro p' hp'
    have hn : FactorSystem.H a p' ≠ 0 := by rw [FactorSystem.H_eq]; exact hp'
    let n := FactorSystem.deg p'
    have legal : ∀ g ∈ FactorSystem.system n p', ∀ t ∈ g, ∀ i ∈ t.2,
        i < FactorSystem.width n + FactorSystem.width n := by
      intro g hg
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
      exact FactorSystem.cleaned _ _
    obtain ⟨w, hw, _, he⟩ := ok K a l hl _ _ legal (FactorSystem.system_dim a n p' hn)
    have sol (y : List K) : y ∈ w.map (List.map (ZeroCode.val a)) ↔
        ∃ u : FactorSystem.bothIx n → K, y = List.ofFn u ∧ ∀ g ∈ FactorSystem.system n p',
          MvPolynomial.eval u (ZeroCode.poly a (FactorSystem.width n + FactorSystem.width n) g) = 0 := by
      have h := Set.ext_iff.mp he y
      rw [Finset.mem_coe, List.mem_toFinset] at h
      exact h
    let w' : FactorStep.Table := w.map (FactorSystem.output n)
    have hw' : w' ∈ FactorSystem.make f (l, p') := Part.mem_map (List.map (FactorSystem.output n)) hw
    have full : ∀ q r : MvPolynomial (Fin 2) K,
        ((q, r) ∈ w'.map (fun t => (FactorSystem.H a t.1, FactorSystem.H a t.2)) ↔
          q * r = FactorSystem.H a p' ∧ ∃ m, q.coeff m = 1) :=
      FactorSystem.correct a p' hn w sol
    have fullStep : ∀ q r : MvPolynomial (Fin 2) K,
        ((q, r) ∈ w'.map (fun t => (FactorStep.H a t.1, FactorStep.H a t.2)) ↔
          q * r = FactorStep.H a p' ∧ ∃ m, q.coeff m = 1) := by
      intro q r
      have hz := full q r
      simp only [FactorSystem.H_eq] at hz
      exact hz
    have hpStep : FactorStep.H a p' ≠ 0 := hp'
    have hspec := FactorStep.choose_spec a hl.1 p' hpStep w' fullStep Z (by
      intro q u
      change (q.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0 ↔
        aeval ![u.1, u.2] (H a q) = 0
      simp [H, map_list_sum, List.map_map, Function.comp_def])
    refine ⟨FactorStep.chooseStep (l, p') w', Part.mem_map _ hw', ?_, hspec.2⟩
    intro q hq
    have hq0 := hspec.1 q hq
    exact ⟨hq0.1, chooseStep_dvd a p' w' full q hq, hq0.2⟩
  have hd : (H a p).totalDegree < 0 + (budget p + 1) := by
    rw [zero_add]
    exact Nat.lt_succ_of_le (degree_bound a p)
  obtain ⟨w, hw, hg, hz⟩ := run_ok step l a Z hstep p hp _ _ hd
  refine ⟨w, hw, fun q hq => ?_, hz⟩
  exact ⟨((hg q hq).2.2.resolve_right (Nat.not_lt_zero _)).1, (hg q hq).2.1⟩

private lemma dvd_subset_V {K : Type} [Field K] [NumberField K] (a : K) (l : A)
    (hl : minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (p q : P) (hdvd : H a q ∣ H a p)
    (L : Type) [Field L] [Algebra ℚ L] (b : L) (hb : Polynomial.aeval b (minpoly ℚ a) = 0) :
    let V := fun t : P =>
      {u : L × L | (t.map (fun j => Polynomial.aeval b (pol j.1) * u.1 ^ j.2.1 * u.2 ^ j.2.2)).sum = 0}
    V q ⊆ V p := by
  intro V u hu
  let evA : Polynomial ℚ →ₐ[ℚ] K := Polynomial.aeval a
  have hsurj : Function.Surjective evA := by
    intro y
    have hy : y ∈ Algebra.adjoin ℚ ({a} : Set K) := by rw [hl.2]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  let e : (Polynomial ℚ ⧸ RingHom.ker evA.toRingHom) ≃ₐ[ℚ] K :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  let g : (Polynomial ℚ ⧸ RingHom.ker evA.toRingHom) →ₐ[ℚ] L :=
    Ideal.Quotient.liftₐ (RingHom.ker evA.toRingHom) (Polynomial.aeval b) (fun r hr => by
      have hr0 : Polynomial.aeval a r = 0 := hr
      obtain ⟨s, hs⟩ := minpoly.dvd ℚ a hr0
      rw [hs, map_mul, hb, zero_mul])
  let φ : K →ₐ[ℚ] L := g.comp e.symm.toAlgHom
  have hφ_aeval (f : Polynomial ℚ) : φ (Polynomial.aeval a f) = Polynomial.aeval b f := by
    change g (e.symm (evA f)) = Polynomial.aeval b f
    have hmk : e (Ideal.Quotient.mk (RingHom.ker evA.toRingHom) f) = evA f := rfl
    rw [← hmk, e.symm_apply_apply]
    rfl
  have hφval (v : A) : φ (val a v) = Polynomial.aeval b (pol v) := hφ_aeval (pol v)
  have hev (t : P) : aeval ![u.1, u.2] (MvPolynomial.map φ.toRingHom (H a t)) =
      (t.map (fun j => Polynomial.aeval b (pol j.1) * u.1 ^ j.2.1 * u.2 ^ j.2.2)).sum := by
    simp [H, map_list_sum, List.map_map, Function.comp_def, MvPolynomial.map_C, hφval]
  obtain ⟨r, hr⟩ := hdvd
  have hmap := congrArg (fun x => aeval ![u.1, u.2] (MvPolynomial.map φ.toRingHom x)) hr
  rw [map_mul, map_mul] at hmap
  change (p.map (fun j => Polynomial.aeval b (pol j.1) * u.1 ^ j.2.1 * u.2 ^ j.2.2)).sum = 0
  rw [← hev p, hmap, hev q,
    show (q.map (fun j => Polynomial.aeval b (pol j.1) * u.1 ^ j.2.1 * u.2 ^ j.2.2)).sum = 0 from hu,
    zero_mul]

end
end GeoSupport

set_option maxHeartbeats 1500000 in
theorem Conjectures.CenterManuscripts.IntegralGeometricSupport : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); (∃ f : A × P →. (List (A × A) × List P), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Z a p ≠ Set.univ → ∃ w ∈ f (l,p), (∀ q ∈ w.2, Abs a q ∧ ∀ (L : Type) [Field L] [Algebra ℚ L] (b : L), Polynomial.aeval b (minpoly ℚ a) = 0 → let V := fun t : P => {u : L × L | (t.map (fun j => Polynomial.aeval b (pol j.1) * u.1^j.2.1 * u.2^j.2.2)).sum = 0}; V q ⊆ V p) ∧ Z a p = (↑(w.1.map (fun t => (val a t.1,val a t.2))).toFinset : Set (K × K)) ∪ ⋃ q ∈ w.2.toFinset, Z a q)) := by
  classical
  intro A P pol valid val Z H Abs
  obtain ⟨F, pf, hF⟩ := GeoSupport.factor_dvd
  obtain ⟨G, pg, hG⟩ := Conjectures.CenterManuscripts.FieldGeometricFactorTest
  obtain ⟨J, pj, hJ⟩ := Conjectures.CenterManuscripts.IntegralSplitExceptions
  let Out := List (A × A) × List P
  let X := (A × P) × List P
  let T := X × ℕ × Out
  let item : T → P := fun t => t.1.2[t.2.1]?.getD []
  have ci : Computable item := Computable.option_getD
    (Computable.list_getElem?.comp (Computable.snd.comp Computable.fst)
      (Computable.fst.comp Computable.snd)) (Computable.const [])
  let arg : T → A × P := fun t => (t.1.1.1, item t)
  have ca : Computable arg :=
    (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair ci
  let old : T → Out := fun t => t.2.2
  have co : Computable old := Computable.snd.comp Computable.snd
  let step : T →. Out := fun t => (G (arg t)).bind fun b =>
    bif b then Part.some ((old t).1, item t :: (old t).2)
    else (J (arg t)).map (fun w => (w ++ (old t).1, (old t).2))
  have ps : Partrec step := by
    apply (pg.comp ca).bind
    have c1 : Computable (fun t : T × Bool => (old t.1).1) :=
      Computable.fst.comp (co.comp Computable.fst)
    have c2 : Computable (fun t : T × Bool => (old t.1).2) :=
      Computable.snd.comp (co.comp Computable.fst)
    apply Partrec.cond Computable.snd
    · exact (c1.pair (Computable.list_cons.comp (ci.comp Computable.fst) c2)).partrec
    · apply (pj.comp (ca.comp Computable.fst)).map
      exact (Computable.list_append.comp Computable.snd (c1.comp Computable.fst)).pair
        (c2.comp Computable.fst)
  let scan := fun x : X => Nat.rec (motive := fun _ => Part Out)
    (Part.some ([], [])) (fun i ih => ih.bind fun z => step (x, i, z))
  refine ⟨fun a => (F a).bind fun w => scan (a, w) w.length, ?_, ?_⟩
  · apply pf.bind
    exact Partrec.nat_rec (h := fun x z => step (x, z))
      (Computable.list_length.comp Computable.snd)
      (Computable.const (([], []) : Out)).partrec ps
  intro K _ _ a l hl p hp
  have ne : H a p ≠ 0 := by
    intro h
    apply hp
    apply Set.eq_univ_of_forall
    intro u
    have e := congrArg (MvPolynomial.eval ![u.1, u.2]) h
    simp [H, map_list_sum, Function.comp_def] at e
    exact e
  obtain ⟨w, hw, irrdvd, cover⟩ := hF K a l hl p ne
  let ev := fun t : A × A => (val a t.1, val a t.2)
  have go (k : ℕ) (hk : k ≤ w.length) :
      ∃ z ∈ scan ((l, p), w) k,
        (∀ q ∈ z.2, Abs a q ∧ GeoSupport.H a q ∣ GeoSupport.H a p) ∧
        ∀ u, (∃ q ∈ w.take k, u ∈ Z a q) ↔
          u ∈ z.1.map ev ∨ ∃ q ∈ z.2, u ∈ Z a q := by
    induction k with
    | zero => exact ⟨([], []), Part.mem_some _, by simp⟩
    | succ k ih =>
      have lt : k < w.length := hk
      obtain ⟨z, hz, habs, he⟩ := ih (by omega)
      have hqd := irrdvd _ (List.getElem_mem lt)
      have hi : Irreducible (H a w[k]) := hqd.1
      have hdvd : GeoSupport.H a w[k] ∣ GeoSupport.H a p := hqd.2
      have hi' : item (((l, p), w), k, z) = w[k] := by
        simp [item, List.getElem?_eq_getElem lt]
      have ha : arg (((l, p), w), k, z) = (l, w[k]) := congrArg (Prod.mk l) hi'
      obtain ⟨b, hb, ok⟩ := hG K a l hl w[k] hi
      cases b with
      | true =>
        refine ⟨(z.1, w[k] :: z.2), Part.mem_bind_iff.mpr ⟨z, hz, ?_⟩, ?_, ?_⟩
        · unfold step
          rw [ha]
          exact Part.mem_bind_iff.mpr ⟨true, hb, by simp [hi', old]⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨ok.mp rfl, hdvd⟩
          · exact habs q hq'
        · intro u
          rw [List.take_succ_eq_append_getElem lt]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            or_and_right, exists_or, exists_eq_left, he u]
          exact or_assoc.trans (or_congr Iff.rfl or_comm)
      | false =>
        obtain ⟨v, hv, hvz⟩ := hJ K a l hl w[k] hi (fun h => Bool.false_ne_true (ok.mpr h))
        refine ⟨(v ++ z.1, z.2), Part.mem_bind_iff.mpr ⟨z, hz, ?_⟩, habs, ?_⟩
        · unfold step
          rw [ha]
          refine Part.mem_bind_iff.mpr ⟨false, hb, ?_⟩
          rw [Part.eq_some_iff.mpr hv]
          simp [old]
        · intro u
          rw [List.take_succ_eq_append_getElem lt]
          have hvz' : (↑(v.map ev).toFinset : Set (K × K)) = Z a w[k] := hvz
          have hu : u ∈ v.map ev ↔ u ∈ Z a w[k] := by
            rw [← hvz']
            exact List.mem_toFinset.symm
          simp only [List.map_append, List.mem_append, List.mem_singleton,
            or_and_right, exists_or, exists_eq_left, he u, hu]
          exact or_comm.trans or_assoc.symm
  obtain ⟨z, hz, ho, he⟩ := go w.length le_rfl
  refine ⟨z, Part.mem_bind_iff.mpr ⟨w, hw, hz⟩, ?_, ?_⟩
  · intro q hq
    refine ⟨(ho q hq).1, fun L _ _ b hb => ?_⟩
    exact GeoSupport.dvd_subset_V a l hl p q (ho q hq).2 L b hb
  · have cover' : Z a p = ⋃ q ∈ w.toFinset, Z a q := cover
    rw [cover']
    ext u
    simpa only [Set.mem_iUnion, Set.mem_union, exists_prop, Finset.mem_coe,
      List.mem_toFinset, List.take_length, ev] using he u
