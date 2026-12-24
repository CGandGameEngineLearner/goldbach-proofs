import Mathlib
import Conjectures.CenterManuscripts.FieldSystemWitness
import Conjectures.CenterManuscripts.FieldPowerInverse

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §2 (53bd725dcc), FieldOpenChartClassifier.

Verified sources in CGandGameEngineLearner/goldbach-proofs at
00163429f099ba31ef6fad5f95f3a76049047d85:
* FieldSystemWitness by @wuumark, sub_a9bb17a58edb92226609f3f407965e60,
  for FieldSysCommon's power-basis arithmetic, evaluation, search and folds.
* FieldPowerInverse by @bailunuankong, sub_6aef45814117c81e6d7c2b2c2bce5d5e,
  to invert the denominator in the finite branch.
We test the defining equation and the pole condition together. The same
test filters the finite list and drives the independent infinite search. -/

namespace ATChart
open FieldSysCommon Computable
noncomputable section

abbrev Point := A × A
abbrev Chart := P × P × List P
abbrev Input := A × Chart
abbrev Result := List (List A) ⊕ Point

def keep (i : Input) (x : Point) : Bool :=
  evalZero i.1 i.2.1 x.1 x.2 && !evalZero i.1 i.2.2.1 x.1 x.2

set_option maxHeartbeats 1000000 in
lemma keepC : Computable₂ keep := by
  have cl : Computable (fun t : Input × Point => t.1.1) := fst.comp fst
  have cp : Computable (fun t : Input × Point => t.1.2.1) := fst.comp (snd.comp fst)
  have cd : Computable (fun t : Input × Point => t.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have h₁ := isZeroAC.comp cl (evalPolyAC.comp snd cp)
  have h₂ := isZeroAC.comp cl (evalPolyAC.comp snd cd)
  exact (Primrec.and.to_comp.comp h₁ (Primrec.not.to_comp.comp h₂)).to₂

lemma filterC : Computable₂ (fun i (v : List Point) => v.filter (keep i)) := by
  have cb : Computable₂ (fun t : Input × List Point => fun p : Point × List Point =>
      cond (keep t.1 p.1) (p.1 :: p.2) p.2) :=
    (Computable.cond (keepC.comp (fst.comp fst) (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)).to₂
  apply (foldC snd (const []) cb).of_eq
  rintro ⟨i,v⟩
  change v.foldr (fun x r => cond (keep i x) (x :: r) r) [] = v.filter (keep i)
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.foldr_cons,ih,List.filter_cons]
    cases keep i x <;> simp

def row (inv : A × A → A) (i : Input) (x : Point) : List A :=
  i.2.2.2.map fun g =>
    mulA (evalPolyA g x.1 x.2) (inv (i.1, evalPolyA i.2.2.1 x.1 x.2))

lemma rowC {inv : A × A → A} (ci : Computable inv) : Computable₂ (row inv) := by
  have cd : Computable (fun t : Input × Point =>
      inv (t.1.1, evalPolyA t.1.2.2.1 t.2.1 t.2.2)) :=
    ci.comp ((fst.comp fst).pair (evalPolyAC.comp snd (fst.comp (snd.comp (snd.comp fst)))))
  have ct : Computable₂ (fun t : Input × Point => fun g : P =>
      mulA (evalPolyA g t.2.1 t.2.2) (inv (t.1.1, evalPolyA t.1.2.2.1 t.2.1 t.2.2))) :=
    (mulAC.comp (evalPolyAC.comp (snd.comp fst) snd) (cd.comp fst)).to₂
  exact mapC (snd.comp (snd.comp (snd.comp fst))) ct

def program (f : A × List P → Option (List Point) × Point)
    (inv : A × A → A) (s : Input →. Point) (i : Input) : Part Result :=
  let v := (f (i.1,[i.2.1])).1
  cond v.isSome
    (Part.some (Sum.inl (((v.getD []).filter (keep i)).map (row inv i))))
    ((s i).map Sum.inr)

lemma programC {f : A × List P → Option (List Point) × Point}
    {inv : A × A → A} {s : Input →. Point} (cf : Computable f)
    (ci : Computable inv) (cs : Partrec s) : Partrec (program f inv s) := by
  have cv : Computable (fun i : Input => (f (i.1,[i.2.1])).1) :=
    fst.comp (cf.comp (fst.pair (list_cons.comp (fst.comp snd) (const []))))
  have cw : Computable (fun i : Input => ((f (i.1,[i.2.1])).1.getD []).filter (keep i)) :=
    filterC.comp Computable.id (Primrec.option_getD_default.to_comp.comp cv)
  exact Partrec.cond (Primrec.option_isSome.to_comp.comp cv)
    (sumInl.comp (mapC cw (rowC ci))).partrec (cs.map (sumInr.comp snd).to₂)

private lemma transfer {T U V W : Type} [DecidableEq W]
    (v : List T) (dec : T → U) (norm : V → W) (test : T → Bool)
    (out : T → V) (φ : U → W) (D : Set U)
    (nd : (v.map dec).Nodup)
    (mem : ∀ x, x ∈ (v.filter test).map dec ↔ x ∈ D)
    (agree : ∀ t, test t → norm (out t) = φ (dec t))
    (inj : Set.InjOn φ D) :
    let w := ((v.filter test).map out).map norm
    w.Nodup ∧ (↑w.toFinset : Set W) = φ '' D := by
  intro w
  have h : w = ((v.filter test).map dec).map φ := by
    unfold w
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun t ht => agree t (List.mem_filter.mp ht).2
  rw [h]
  constructor
  · refine List.Nodup.map_on (fun x hx y hy e => inj ((mem x).mp hx) ((mem y).mp hy) e) ?_
    exact nd.sublist (List.filter_sublist.map _)
  · ext y
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, (mem t).mp ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, (mem t).mpr ht, rfl⟩

end
end ATChart

open ATChart in
theorem Conjectures.CenterManuscripts.FieldOpenChartClassifier : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); (∃ f : A × List P → Option (List (A × A)) × (A × A), Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; let y := f (l,S); match y.1 with | none => X.Infinite ∧ (val a y.2.1,val a y.2.2) ∈ X | some v => let w := v.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ X)) → (∃ g : A × C →. (List (List A) ⊕ (A × A)), Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ c : C, good a c → ∃ z ∈ g (l,c), (match z with | .inl v => let w := v.map (List.map (val a)); w.Nodup ∧ (↑w.toFinset : Set (List K)) = (φ a c) '' (U a c) | .inr t => (U a c).Infinite ∧ (val a t.1,val a t.2) ∈ U a c))) := by
  classical
  intro A P pol valid val Z C ev U φ good given
  obtain ⟨f,cf,hf⟩ := given
  obtain ⟨inv,ci,hi⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  obtain ⟨s,cs,hs⟩ := FieldSysCommon.search keepC
  refine ⟨program f inv s, programC cf ci cs, ?_⟩
  intro K _ _ a l hl c hc
  let dec := fun t : Point => (val a t.1,val a t.2)
  have ok (t : Point) : keep (l,c) t = true ↔ dec t ∈ U a c := by
    change (FieldSysCommon.evalZero l c.1 t.1 t.2 && !FieldSysCommon.evalZero l c.2.1 t.1 t.2) = true ↔ _
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, FieldSysCommon.evalZero_iff a hl.1,
      FieldSysCommon.evalZero_iff a hl.1]
    rfl
  have ht := hf K a l hl [c.1]
  dsimp only at ht
  have hset : {u : K × K | ∀ p ∈ [c.1], u ∈ Z a p} = Z a c.1 := by ext; simp
  rw [hset] at ht
  cases ho : (f (l,[c.1])).1 with
  | none =>
    rw [ho] at ht
    have inf : (U a c).Infinite := by
      refine Set.Infinite.mono ?_ (ht.1.sdiff hc.1)
      rintro x ⟨hx,hb⟩
      exact ⟨hx,fun hz => hb ⟨hx,hz⟩⟩
    obtain ⟨⟨x,y⟩,hxy⟩ := inf.nonempty
    obtain ⟨u,rfl⟩ := FieldSysCommon.val_onto a hl.2 x
    obtain ⟨v,rfl⟩ := FieldSysCommon.val_onto a hl.2 y
    obtain ⟨t,hm,hk⟩ := hs (l,c) ⟨(u,v),(ok (u,v)).mpr hxy⟩
    refine ⟨Sum.inr t, ?_, inf, (ok t).mp hk⟩
    simp only [program,ho]
    exact Part.mem_map Sum.inr hm
  | some v =>
    rw [ho] at ht
    have mem (x : K × K) : x ∈ (v.filter (keep (l,c))).map dec ↔ x ∈ U a c := by
      constructor
      · intro hx
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
        exact (ok t).mp (List.mem_filter.mp ht).2
      · intro hx
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ((ht.2 x).mpr hx.1)
        exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,(ok t).mpr hx⟩,rfl⟩
    have agree (t : Point) (ht : keep (l,c) t) :
        List.map (val a) (row inv (l,c) t) = φ a c (dec t) := by
      let d := FieldSysCommon.evalPolyA c.2.1 t.1 t.2
      have den : val a d = ev a (dec t) c.2.1 := FieldSysCommon.val_evalPolyA a _ _ _
      have hn : val a d ≠ 0 := by rw [den]; exact ((ok t).mp ht).2
      have hi' := (hi K a l hl d hn).1
      have hrec : val a (inv (l,d)) = (val a d)⁻¹ := eq_inv_of_mul_eq_one_right hi'
      unfold row φ
      rw [List.map_map]
      apply List.map_congr_left
      intro g _
      change FieldSysCommon.val a (FieldSysCommon.mulA
        (FieldSysCommon.evalPolyA g t.1 t.2) (inv (l,d))) = _
      rw [FieldSysCommon.val_mulA, FieldSysCommon.val_evalPolyA, div_eq_mul_inv]
      exact congrArg ((ev a (dec t) g) * ·) (hrec.trans (congrArg Inv.inv den))
    refine ⟨Sum.inl ((v.filter (keep (l,c))).map (row inv (l,c))),?_,?_⟩
    · simp only [program,ho]
      exact Part.mem_some _
    exact ATChart.transfer v dec (List.map (val a)) (keep (l,c)) (row inv (l,c))
      (φ a c) (U a c) ht.1 mem agree hc.2
