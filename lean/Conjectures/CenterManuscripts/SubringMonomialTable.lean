import Mathlib

import Conjectures.CenterManuscripts.FieldSystemVerification
open FieldSysCommon Computable
set_option maxHeartbeats 800000 in
theorem Conjectures.CenterManuscripts.SubringMonomialTable : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let W := fun {K : Type} [Field K] [NumberField K] (s : Set K) (n : ℕ) => {z : K | ∃ w : List K, w.length ≤ n ∧ (∀ t ∈ w, t ∈ s) ∧ w.prod = z}; ∃ f : A × B × ℕ →. B, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (n : ℕ), ∃ w ∈ f (l,s,n), S a w = W (S a s) n) := by
  classical
  intro A P pol valid val Z B T S R O W
  let step (s r : B) : B := [1] :: s.flatMap (fun x => r.map (mulA x))
  have cs : Computable₂ step := by
    have b : Computable₂ (fun t : B × B => fun p : A × B =>
        (t.2.map (mulA p.1)) ++ p.2) :=
      (list_append.comp (mapC (snd.comp fst)
        (mulAC.comp (fst.comp (snd.comp fst)) snd).to₂) (snd.comp snd)).to₂
    apply (list_cons.comp (const ([1] : A)) (foldC fst (const []) b)).to₂.of_eq
    rintro ⟨s,r⟩
    change [1] :: s.foldr (fun v w => r.map (mulA v) ++ w) [] = [1] :: s.flatMap (fun v => r.map (mulA v))
    congr 1
    induction s <;> simp [*]
  let go (s : B) (n : ℕ) := Nat.rec (motive := fun _ => B) [[1]] (fun _ r => step s r) n
  have cg : Computable (fun t : A × B × ℕ => go t.2.1 t.2.2) :=
    Computable.nat_rec (snd.comp snd) (const [[1]]) (cs.comp (fst.comp (snd.comp fst)) (snd.comp snd)).to₂
  refine ⟨_, cg, ?_⟩
  intro K _ _ a l hl s n
  refine ⟨go s n, Part.mem_some _, ?_⟩
  have one : val a [1] = (1 : K) := by simp [val,pol]
  ext z
  change z ∈ (↑((go s n).map (val a)).toFinset : Set K) ↔ _
  simp only [Set.mem_setOf_eq,List.mem_toFinset,Finset.mem_coe,List.mem_map]
  induction n generalizing z with
  | zero => simp [go,W,one,eq_comm]
  | succ n ih =>
    change (∃ y ∈ step s (go s n), val a y = z) ↔ ∃ w : List K, w.length ≤ n+1 ∧ (∀ t ∈ w, t ∈ S a s) ∧ w.prod = z
    dsimp only [step]
    unfold B A at *
    simp only [List.mem_cons,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨y, h, rfl⟩
      rcases h with rfl | ⟨b,hb,c,hc,rfl⟩
      · exact ⟨[],by simp [one]⟩
      · obtain ⟨w,hw,hm,hp⟩ := (ih _).mp ⟨c,hc,rfl⟩
        refine ⟨val a b :: w, by simpa using hw, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hb,rfl⟩)
          · exact hm t ht
        · rw [List.prod_cons,hp]
          exact (val_mulA a b c).symm
    · rintro ⟨w,hw,hm,rfl⟩
      cases w with
      | nil => exact ⟨_,.inl rfl,one⟩
      | cons t w =>
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hm t (by simp)))
        obtain ⟨c,hc,hp⟩ := (ih w.prod).mpr ⟨w,by simpa using hw,fun u hu => hm u (by simp [hu]),rfl⟩
        refine ⟨_, .inr ⟨b,hb,c,hc,rfl⟩, ?_⟩
        rw [List.prod_cons, ← hp]
        exact val_mulA a b c
