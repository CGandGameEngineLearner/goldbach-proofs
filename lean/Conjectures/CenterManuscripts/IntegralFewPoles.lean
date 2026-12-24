import Mathlib
import Conjectures.CenterManuscripts.IntegralConjugatePoleValues


/- Search the union of two decidable certificate spaces. No negative certificate
   for rationality is needed. If both tests succeed, either verified chart works. -/
namespace ChartChoice
open Computable FieldSysCommon Polynomial SplitPoleTable SplitCoordinates Twin

variable {inv : Inv}

lemma pipe {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {f : X →. Y} {g : Y →. Z} (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun x => (f x).bind g) := hf.bind (hg.comp snd).to₂

lemma baseCase (H : Aff) (J : Tor) (ci : Computable₂ inv) (hi : invOK inv) :
    ∃ f : Job × Pack →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → ∀ s q F D w, line a q ≠ 0 → faithful a q F w →
        ∃ r ∈ f ((l,s,q,F,D),w), quality a (source a s q F D) r := by
  obtain ⟨f,cf,hf⟩ := runReady H J ci
  obtain ⟨g,cg,hg⟩ := SplitPoleTable.table
  have head : Computable (fun t : Job × Pack => (t.1.1,univar t.1.2.2.1)) :=
    (fst.comp fst).pair (univarC.comp (fst.comp (snd.comp (snd.comp fst))))
  have out : Computable₂ (fun t : Job × Pack => fun roots : B =>
      (t.1.1,t.1.2.1,t.2,t.1.2.2.2.2 ++ roots)) := by
    have v : Computable (fun t : (Job × Pack) × B => t.1.1) := fst.comp fst
    exact ((fst.comp v).pair ((fst.comp (snd.comp v)).pair ((snd.comp fst).pair
      (list_append.comp (snd.comp (snd.comp (snd.comp (snd.comp v)))) snd)))).to₂
  refine ⟨_,pipe ((cg.comp head).map out) cf,?_⟩
  intro K _ _ a l ha s q F D w hq hw
  obtain ⟨u,hu,_,hspec⟩ := hg K a l ha.1 ha.2 (univar q) hq
  have he : exceptions a q D (D ++ u) := by
    intro x
    rw [List.map_append,List.mem_append,hspec]
    rfl
  obtain ⟨r,hr,h⟩ := hf K a l ha (hi K a l ha) s q F D w _ hw he
  exact ⟨r,Part.mem_bind_iff.mpr ⟨_,Part.mem_map (fun t => (l,s,w,D ++ t)) hu,hr⟩,h⟩

lemma torusCase (H : Unitary) (ci : Computable₂ inv) (hi : invOK inv) :
    ∃ f : Job × Plan →. Result, Partrec f ∧ ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] (a : K) (l : A) (z : L) (e : K →+* L) (σ : L ≃ₐ[ℚ] L),
      goodField a l → ∀ s q F D p, line a q ≠ 0 → consistent a q F p z e σ →
        ∃ r ∈ f ((l,s,q,F,D),p), quality a (source a s q F D) r := by
  obtain ⟨f,cf,hf⟩ := Twin.dispatch H ci hi
  obtain ⟨g,cg,hg⟩ := SplitPoleTable.table
  have c : Computable (fun v : Job × Plan =>
      (v.2.1.1.1,univar (rise v.2.1.1.2 v.1.2.2.1))) := by
    have mb : Computable (fun v : Job × Plan => v.2.1.1) := fst.comp (fst.comp snd)
    exact (fst.comp mb).pair
      (univarC.comp (riseC.comp (snd.comp mb) (fst.comp (snd.comp (snd.comp fst)))))
  refine ⟨_,pipe ((cg.comp c).map buildC) cf,?_⟩
  intro K L _ _ _ _ a l z e σ ha s q F D p hq hz
  have hn : line z (rise p.1.1.2 q) ≠ 0 := by
    rw [line_up hz.1.2.1,Polynomial.map_ne_zero_iff e.injective]
    exact hq
  obtain ⟨u,hu,_,ht⟩ := hg L z _ hz.1.1.1 hz.1.1.2 (univar (rise p.1.1.2 q)) hn
  have he : exceptions z (rise p.1.1.2 q) (liftList p.1.1.2 D) (liftList p.1.1.2 D ++ u) := by
    intro x
    rw [List.map_append,List.mem_append,ht]
    rfl
  obtain ⟨r,hr,h⟩ := hf K L a l z e σ ha s q F D p u hz he
  exact ⟨r,Part.mem_bind_iff.mpr ⟨_,Part.mem_map (build s D p) hu,hr⟩,h⟩

abbrev Choice := Bool × Pack × Plan

def accepts (f : A → Bool) (inv : Inv) (j : Job) (c : Choice) :=
  bif c.1 then ok inv (task j) c.2.1 else Twin.test f inv (task j) c.2.2

lemma acceptsC {f : A → Bool} (cf : Computable f) (ci : Computable₂ inv) :
    Computable₂ (accepts f inv) := by
  refine Computable₂.mk ?_
  exact Computable.cond (fst.comp snd) ((okC ci).comp (taskC.comp fst) (fst.comp (snd.comp snd)))
    ((Twin.testC cf ci).comp (taskC.comp fst) (snd.comp (snd.comp snd)))

lemma existsChoice {K : Type} [Field K] [NumberField K] {a : K} {l : A}
    {f : A → Bool} (hf : rightLegal f) (ha : goodField a l) (hi : invOK inv)
    (s D : B) {q : P} {F : List P} (hq : line a q ≠ 0) (hF : few a q F) :
    ∃ c, accepts f inv (l,s,q,F,D) c = true := by
  by_cases hs : rational a q F
  · obtain ⟨w,hw⟩ := pack_exists ha hq hF hs
    exact ⟨(true,w,default),(ok_spec ha (hi K a l ha) _).mpr hw⟩
  obtain ⟨p,hp⟩ := existsPlan hf ha hi (Twin.nz hs) hF hs
  exact ⟨(false,default,p),hp⟩

theorem solve (H : Aff) (J : Tor) (U : Unitary) :
    ∃ f : Job →. Result, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), goodField a l → ∀ s q F D, few a q F →
        ∃ r ∈ f (l,s,q,F,D), quality a (source a s q F D) r := by
  obtain ⟨inv,ci,hi⟩ := inverseProgram
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldValidityTest
  obtain ⟨g,cg,hg⟩ := FieldSysCommon.search (acceptsC cf ci)
  obtain ⟨u,cu,hu⟩ := baseCase H J ci hi
  obtain ⟨v,cv,hv⟩ := torusCase U ci hi
  have ct : Computable trivialQ := zeroTestC.comp fst (univarC.comp (fst.comp (snd.comp snd)))
  have cLeft : Computable (fun w : Job × Choice => (w.1,w.2.2.1)) :=
    fst.pair (fst.comp (snd.comp snd))
  have cRight : Computable (fun w : Job × Choice => (w.1,w.2.2.2)) :=
    fst.pair (snd.comp (snd.comp snd))
  refine ⟨_,Partrec.cond ct (const emptyAnswer).partrec (cg.bind
    (Partrec.cond (fst.comp snd) (cu.comp cLeft) (cv.comp cRight)).to₂),?_⟩
  intro K _ _ a l ha s q F D hF
  have ht : trivialQ (l,s,q,F,D) = true ↔ line a q = 0 := zero_spec ha.1 _
  dsimp only
  cases h : trivialQ (l,s,q,F,D) with
  | true =>
    have hq := ht.mp h
    exact ⟨emptyAnswer,Part.mem_some _,by simp [quality,emptyAnswer,source,hq]⟩
  | false =>
    have hq : line a q ≠ 0 := mt ht.mpr (by simp [h])
    obtain ⟨⟨b,w,p⟩,hc,ha'⟩ := hg _ (existsChoice hf ha hi s D hq hF)
    cases b with
    | true =>
      have hw := (ok_spec ha (hi K a l ha) (q := q) (F := F) w).mp ha'
      obtain ⟨r,hr,ans⟩ := hu K a l ha s q F D w hq hw
      refine ⟨r,?_,ans⟩
      simp only [Bool.cond_false]
      exact Part.mem_bind_iff.mpr ⟨_,hc,hr⟩
    | false =>
      change Twin.test f inv (l,q,F) p = true at ha'
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ha'
      obtain ⟨L,i,j,z,e,σ,hz⟩ := interpret hf ha h₁
      have hPlan : consistent a q F p z e σ :=
        ⟨hz,(ok_spec hz.1 (hi L z _ hz.1) _).mp h₂⟩
      obtain ⟨r,hr,ans⟩ := hv K L a l z e σ ha s q F D p hq hPlan
      refine ⟨r,?_,ans⟩
      simp only [Bool.cond_false]
      exact Part.mem_bind_iff.mpr ⟨_,hc,hr⟩
end ChartChoice

theorem Conjectures.CenterManuscripts.IntegralFewPoles : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); let uni := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => (p.map (fun t => Polynomial.C (algebraMap K (AlgebraicClosure K) (val a t.1 * (0 : K)^t.2.2)) * (Polynomial.X : Polynomial (AlgebraicClosure K))^t.2.1)).sum; let many := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) (F : List P) => let Q := uni a q; let poles : Set (Option (AlgebraicClosure K)) := {z | ∃ p ∈ F, uni a p ≠ 0 ∧ match z with | none => Q.natDegree < (uni a p).natDegree | some x => (uni a p).rootMultiplicity x < Q.rootMultiplicity x}; Q ≠ 0 ∧ 3 ≤ poles.ncard; (∃ f : A × B × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B), ∃ r ∈ f (l,s,F,D), answer a {x | x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,0) p ∈ O a s} r) → (∃ f : A × B × List P × B × Option A →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (D : B) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → ∃ r ∈ f (l,s,F,D,b), answer a {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ x ∉ D.map (val a) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s} r) → (∃ f : A × B × P × List P × B →. (Option B × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (q : P) (F : List P) (D : B), ¬ many a q F → ∃ r ∈ f (l,s,q,F,D), answer a {x | x ∉ D.map (val a) ∧ ev a (x,0) q ≠ 0 ∧ ∀ p ∈ F, ev a (x,0) p / ev a (x,0) q ∈ O a s} r)) := by
  classical
  intro A P pol valid val Z B T S R O ev answer uni many H J
  have qual (K : Type) [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) :
      answer a Y r ↔ SplitCoordinates.quality a Y r := by
    rcases r with ⟨_|u,y⟩ <;> rfl
  have aff : SplitCoordinates.Aff := by
    obtain ⟨g,cg,hg⟩ := H
    refine ⟨g,cg,?_⟩
    intro K _ _ a l ha s G D
    obtain ⟨r,hr,h⟩ := hg K a l ha s G D
    exact ⟨r,hr,(qual K a _ r).mp h⟩
  have tor : SplitCoordinates.Tor := by
    obtain ⟨g,cg,hg⟩ := J
    refine ⟨g,cg,?_⟩
    intro K _ _ a l ha s G D
    obtain ⟨r,hr,h⟩ := hg K a l ha s G D none (AlgEquiv.refl : K ≃ₐ[ℚ] K) (fun _ => rfl) (by simp)
    refine ⟨r,hr,?_⟩
    simp only [Option.isSome_none,Bool.false_eq_true,false_implies,true_and] at h
    exact (qual K a _ r).mp h
  have hJ : Twin.Unitary := by
    obtain ⟨g,cg,hg⟩ := J
    refine ⟨g,cg,?_⟩
    intro K _ _ a l ha s w D d σ hw hs hd hn
    obtain ⟨r,hr,h⟩ := hg K a l ha s (SplitCoordinates.arguments w) D (some d) σ hs
      (by simp only [Option.mem_some_iff]; rintro _ rfl; exact ⟨hd,hn⟩)
    refine ⟨r,hr,?_⟩
    have h' := (qual K a _ r).mp h
    convert h' using 1
    ext x
    simp only [Twin.normSet,SplitCoordinates.target,Set.mem_ofPred_eq,hw,
      true_implies,SplitCoordinates.other,Bool.cond_true,Option.isSome_some]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  obtain ⟨f,cf,hf⟩ := ChartChoice.solve aff tor hJ
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha s q F D hm
  have e : uni a = SplitCoordinates.uni a := funext fun p => (SplitCoordinates.uni_eq a p).symm
  unfold many at hm
  rw [e] at hm
  have few : SplitCoordinates.few a q F := by
    rintro ⟨hn,hc⟩
    apply hm
    refine ⟨hn,?_⟩
    convert hc using 2
    ext t
    cases t <;> rfl
  obtain ⟨r,hr,h⟩ := hf K a l ha s q F D few
  refine ⟨r,hr,?_⟩
  unfold SplitCoordinates.source at h
  simp only [SplitCoordinates.line_eval] at h
  exact (qual K a _ r).mpr h
