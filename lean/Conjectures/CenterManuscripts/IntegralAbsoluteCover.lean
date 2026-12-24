import Mathlib

set_option maxHeartbeats 1500000 in
theorem Conjectures.CenterManuscripts.IntegralAbsoluteCover : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); (∃ F : A × P →. List P, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, H a p ≠ 0 → ∃ w ∈ F (l,p), (∀ q ∈ w, Irreducible (H a q)) ∧ Z a p = ⋃ q ∈ w.toFinset, Z a q) → (∃ G : A × P →. Bool, Partrec G ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ∃ b ∈ G (l,p), (b = true ↔ Abs a p)) → (∃ f : A × P →. List (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ¬ Abs a p → ∃ w ∈ f (l,p), (↑(w.map (fun t => (val a t.1,val a t.2))).toFinset : Set (K × K)) = Z a p) → (∃ f : A × P →. (List (A × A) × List P), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Z a p ≠ Set.univ → ∃ w ∈ f (l,p), (∀ q ∈ w.2, Abs a q) ∧ Z a p = (↑(w.1.map (fun t => (val a t.1,val a t.2))).toFinset : Set (K × K)) ∪ ⋃ q ∈ w.2.toFinset, Z a q)) := by
  classical
  intro A P pol valid val Z H Abs hf hg hj
  obtain ⟨F, pf, hF⟩ := hf
  obtain ⟨G, pg, hG⟩ := hg
  obtain ⟨J, pj, hJ⟩ := hj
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
    (Part.some ([],[])) (fun i ih => ih.bind fun z => step (x,i,z))
  refine ⟨fun a => (F a).bind fun w => scan (a,w) w.length, ?_, ?_⟩
  · apply pf.bind
    exact Partrec.nat_rec (h := fun x z => step (x,z))
      (Computable.list_length.comp Computable.snd)
      (Computable.const (([],[]) : Out)).partrec ps
  intro K _ _ a l hl p hp
  have ne : H a p ≠ 0 := by
    intro h
    apply hp
    apply Set.eq_univ_of_forall
    intro u
    have e := congrArg (MvPolynomial.eval ![u.1,u.2]) h
    simp [H,map_list_sum, Function.comp_def] at e
    exact e
  obtain ⟨w, hw, irr, cover⟩ := hF K a l hl p ne
  let ev := fun t : A × A => (val a t.1,val a t.2)
  have go (k : ℕ) (hk : k ≤ w.length) :
      ∃ z ∈ scan ((l,p),w) k, (∀ q ∈ z.2, Abs a q) ∧
        ∀ u, (∃ q ∈ w.take k, u ∈ Z a q) ↔
          u ∈ z.1.map ev ∨ ∃ q ∈ z.2, u ∈ Z a q := by
    induction k with
    | zero => exact ⟨([],[]), Part.mem_some _, by simp⟩
    | succ k ih =>
      have lt : k < w.length := hk
      obtain ⟨z,hz,habs,he⟩ := ih (by omega)
      have hi : Irreducible (H a w[k]) := irr _ (List.getElem_mem lt)
      have hi' : item (((l,p),w),k,z) = w[k] := by
        simp [item, List.getElem?_eq_getElem lt]
      have ha : arg (((l,p),w),k,z) = (l,w[k]) := congrArg (Prod.mk l) hi'
      obtain ⟨b, hb, ok⟩ := hG K a l hl w[k] hi
      cases b with
      | true =>
        refine ⟨(z.1,w[k] :: z.2), Part.mem_bind_iff.mpr ⟨z, hz, ?_⟩, ?_, ?_⟩
        · unfold step
          rw [ha]
          exact Part.mem_bind_iff.mpr ⟨true, hb, by simp [hi',old]⟩
        · simp [ok.mp rfl]
          exact habs
        · intro u
          rw [List.take_succ_eq_append_getElem lt]
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,he u]
          exact or_assoc.trans (or_congr Iff.rfl or_comm)
      | false =>
        obtain ⟨v, hv, hvz⟩ := hJ K a l hl w[k] hi (fun h => Bool.false_ne_true (ok.mpr h))
        refine ⟨(v ++ z.1,z.2), Part.mem_bind_iff.mpr ⟨z, hz, ?_⟩, habs, ?_⟩
        · unfold step
          rw [ha]
          refine Part.mem_bind_iff.mpr ⟨false, hb, ?_⟩
          rw [Part.eq_some_iff.mpr hv]
          simp [old]
        · intro u
          rw [List.take_succ_eq_append_getElem lt]
          have hu : u ∈ v.map ev ↔ u ∈ Z a w[k] := by
            rw [← hvz]
            exact List.mem_toFinset.symm
          simp only [List.map_append,List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,he u,hu]
          exact or_comm.trans or_assoc.symm
  obtain ⟨z,hz,ho,he⟩ := go w.length le_rfl
  refine ⟨z, Part.mem_bind_iff.mpr ⟨w,hw,hz⟩, ho, ?_⟩
  rw [cover]
  ext u
  simpa only [Set.mem_iUnion,Set.mem_union,exists_prop,Finset.mem_coe,
    List.mem_toFinset,List.take_length,ev] using he u
