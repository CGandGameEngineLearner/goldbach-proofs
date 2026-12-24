import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification

/-!
Deleting a coded finite set works for any injective computable enumeration.
One more input than the length of the deletion list always suffices.
We compare evaluated elements, so repeated and noncanonical codes are harmless.
-/
namespace OrbitDeletion

open FieldSysCommon Computable

noncomputable section

abbrev B := List A
abbrev Input := A × B × (Option B × A × A)

def seen (l : A) (D : B) (w : A) := D.any (eqA l w)

def clean (l : A) (D w : B) : B :=
  w.foldr (fun x t => bif seen l D x then t else bif seen l t x then t else x::t) []

theorem seenC : Computable (fun u : A × B × A => seen u.1 u.2.1 u.2.2) := by
  have cg : Computable₂ (fun (u : A × B × A) (x : A) => eqA u.1 u.2.2 x) :=
    (eqAC.comp ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair snd))).to₂
  exact anyC (fst.comp snd) cg

theorem cleanC : Computable (fun u : A × B × B => clean u.1 u.2.1 u.2.2) := by
  let step := fun (u : A × B × B) (q : A × B) =>
    bif seen u.1 u.2.1 q.1 then q.2 else bif seen u.1 q.2 q.1 then q.2 else q.1::q.2
  have cb : Computable₂ step := (Computable.cond
    (seenC.comp ((fst.comp fst).pair (((fst.comp snd).comp fst).pair (fst.comp snd))))
    (snd.comp snd) (Computable.cond
      (seenC.comp ((fst.comp fst).pair ((snd.comp snd).pair (fst.comp snd))))
      (snd.comp snd) (list_cons.comp (fst.comp snd) (snd.comp snd)))).to₂
  exact foldC (snd.comp snd) (const []) cb

def block (x y : A) (n : ℕ) : B :=
  (List.range (n+1)).map (fun i => mulA x (powA y i))

def output (u : Input) : Option B × A :=
  Option.casesOn u.2.2.1
    (none, ((clean u.1 u.2.1
      (block u.2.2.2.1 u.2.2.2.2 u.2.1.length))[0]?).getD [])
    (fun w => (some (clean u.1 u.2.1 w),[]))

theorem run : Computable output := by
  have bl : Computable (fun u : Input => block u.2.2.2.1 u.2.2.2.2 u.2.1.length) := by
    apply mapC (g := fun (u : Input) i => mulA u.2.2.2.1 (powA u.2.2.2.2 i))
      (Primrec.list_range.to_comp.comp
        (Primrec.succ.to_comp.comp (list_length.comp (fst.comp snd))))
    have cp : Computable (fun u : Input => u.2.2.2) := snd.comp (snd.comp snd)
    exact (mulAC.comp ((fst.comp cp).comp fst) (powAC.comp ((snd.comp cp).comp fst) snd)).to₂
  have dl := cleanC.comp ((Computable.fst (α := A)).pair ((fst.comp snd).pair bl))
  unfold output
  apply option_casesOn (fst.comp (snd.comp snd))
  · exact (const none).pair (option_getD (list_getElem?.comp dl (const 0)) (const []))
  · exact (Computable.pair (option_some.comp (cleanC.comp
      ((fst.comp fst).pair (((fst.comp snd).comp fst).pair snd)))) (const [])).to₂

variable {K : Type} [Field K] [NumberField K] {a : K} {l : A}
theorem seen_spec (h : minpoly ℚ a = pol l) (D : B) (w : A) :
    seen l D w = true ↔ val a w ∈ D.map (val a) := by
  simp only [seen,List.any_eq_true,eqA_iff a h,List.mem_map]
  exact exists_congr fun _ => and_congr_right' eq_comm

theorem clean_spec (h : minpoly ℚ a = pol l) (D w : B) :
    ((clean l D w).map (val a)).Nodup ∧ ∀ x : K,
      x ∈ (clean l D w).map (val a) ↔ x ∈ w.map (val a) ∧ x ∉ D.map (val a) := by
  induction w with
  | nil => simp [clean]
  | cons u w ih =>
    have eq : clean l D (u::w) =
        (bif seen l D u then clean l D w else
          bif seen l (clean l D w) u then clean l D w else u::clean l D w) := rfl
    rw [eq]
    by_cases hd : seen l D u = true
    · rw [hd,Bool.cond_true]
      have ud := (seen_spec h D u).mp hd
      refine ⟨ih.1, fun x => ?_⟩
      rw [ih.2, List.map_cons,List.mem_cons]
      by_cases he : x = val a u
      · simp [he,ud]
      simp [he]
    · rw [Bool.eq_false_iff.mpr hd,Bool.cond_false]
      have ud := mt (seen_spec h D u).mpr hd
      by_cases ht : seen l (clean l D w) u = true
      · rw [ht,Bool.cond_true]
        have uw := ((ih.2 _).mp ((seen_spec h _ u).mp ht)).1
        refine ⟨ih.1, fun x => ?_⟩
        rw [ih.2,List.map_cons,List.mem_cons]
        by_cases he : x = val a u <;> simp [he,uw]
      · rw [Bool.eq_false_iff.mpr ht,Bool.cond_false,List.map_cons]
        refine ⟨List.nodup_cons.mpr ⟨mt (seen_spec h _ _).mpr ht,ih.1⟩,fun x => ?_⟩
        rw [List.mem_cons,ih.2,List.map_cons,List.mem_cons]
        by_cases he : x = val a u <;> simp [he,ud]

theorem witness (h : minpoly ℚ a = pol l) (D : B) (x y : A)
    (hin : Function.Injective (fun i : ℕ => val a x * val a y ^ i)) :
    let t := clean l D (block x y D.length)
    val a (t[0]?.getD []) ∈ (block x y D.length).map (val a) ∧
    val a (t[0]?.getD []) ∉ D.map (val a) := by
  let w := block x y D.length
  have ne : clean l D w ≠ [] := by
    intro hz
    have sub : w.map (val a) ⊆ D.map (val a) := by
      intro z hmem
      by_contra hh
      have ht := ((clean_spec h D w).2 z).mpr ⟨hmem,hh⟩
      simp [hz] at ht
    have nd : (w.map (val a)).Nodup := by
      simpa [w,block,List.map_map,Function.comp_def,val_mulA,val_powA] using
        (List.nodup_range (n := D.length+1)).map hin
    have le := nd.length_le_of_subset sub
    simp [w,block] at le
  apply ((clean_spec h D w).2 _).mp
  change val a (((clean l D w)[0]?).getD []) ∈ _
  cases ht : clean l D w with
  | nil => contradiction
  | cons z zs => simp

end
end OrbitDeletion

open OrbitDeletion FieldSysCommon

theorem Conjectures.CenterManuscripts.LaurentOrbitDeletion : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let answer := fun {K : Type} [Field K] [NumberField K] (a : K) (Y : Set K) (r : Option B × A) => match r.1 with | none => Y.Infinite ∧ val a r.2 ∈ Y | some w => let v := w.map (val a); v.Nodup ∧ (∀ x : K, (x ∈ v ↔ x ∈ Y)); ∃ g : A × B × (Option B × A × A) →. (Option B × A), Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (D : B) (r : Option B × A × A) (Y : Set K), (∀ w ∈ r.1, ∀ x : K, (x ∈ w.map (val a) ↔ x ∈ Y)) → (r.1 = none → let t := fun n : ℕ => val a r.2.1 * val a r.2.2 ^ n; Function.Injective t ∧ ∀ n, t n ∈ Y) → ∃ z ∈ g (l,D,r), answer a {x | x ∈ Y ∧ x ∉ D.map (val a)} z) := by
  intro A P pol valid val Z B T S R O ev answer
  refine ⟨fun t => Part.some (output t), OrbitDeletion.run, ?_⟩
  intro K _ _ a l hl D r Y hw ht
  obtain ⟨o,x,y⟩ := r
  refine ⟨_,Part.mem_some _,?_⟩
  cases o with
  | some w =>
    obtain ⟨hd,hm⟩ := clean_spec hl.1 D w
    change ((clean l D w).map (val a)).Nodup ∧ _
    refine ⟨hd,fun z => ?_⟩
    exact (hm z).trans (and_congr_left' (hw w (by simp) z))
  | none =>
    obtain ⟨hin,hy⟩ := ht rfl
    obtain ⟨hz,hd⟩ := witness hl.1 D x y hin
    refine And.intro ?_ (And.intro ?_ hd)
    · have hY : Y.Infinite :=
        (Set.infinite_range_of_injective hin).mono (Set.range_subset_iff.mpr hy)
      exact hY.sdiff (List.finite_toSet _)
    · obtain ⟨z,hz',rfl'⟩ := List.mem_map.mp hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz'
      rw [val_mulA,val_powA] at rfl'
      exact (congrArg (fun z => z ∈ Y) rfl').mp (hy i)
