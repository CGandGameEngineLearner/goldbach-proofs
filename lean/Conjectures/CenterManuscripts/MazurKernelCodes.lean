import Mathlib

theorem Conjectures.CenterManuscripts.MazurKernelCodes : (by
  classical
  exact ∀ c : ℕ × ℕ →. List ℕ, Partrec c → ∃ f : ℕ →. List ℕ, Partrec f ∧ ∀ l (S : ℕ → Set ℕ), (∀ j : ℕ, 1 ≤ j → j ≤ 16 → ∃ w ∈ c (l,j), ∀ x, (x ∈ w ↔ x ∈ S j)) → ∃ v ∈ f l, v.Nodup ∧ ∀ x, (x ∈ v ↔ ∃ j, 1 ≤ j ∧ j ≤ 16 ∧ x ∈ S j)) := by
  intro c hc
  let add := fun (a : ℕ) (l : List ℕ) => if a ∈ l then l else a :: l
  have ha : Primrec₂ add := by
    have hp : PrimrecRel (fun (l : List ℕ) (a : ℕ) => a ∈ l) :=
      Primrec.eq.exists_mem_list.of_eq (by intro l a; simp)
    apply Primrec₂.mk
    exact Primrec.ite (hp.comp Primrec.snd Primrec.fst) Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
  let fixL := fun l : List ℕ => l.foldr add []
  have hf : Primrec fixL := by
    apply Primrec.list_foldr (h := fun (_ : List ℕ) (p : ℕ × List ℕ) => add p.1 p.2) Primrec.id (Primrec.const [])
    exact (ha.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have ok (l : List ℕ) : (fixL l).Nodup ∧ ∀ x, x ∈ fixL l ↔ x ∈ l := by
    induction l with
    | nil => simp [fixL]
    | cons a l ih =>
      change (add a (fixL l)).Nodup ∧ ∀ x, x ∈ add a (fixL l) ↔ x ∈ a::l
      by_cases h : a ∈ fixL l
      · simp only [add,h,ite_true,ih.1,true_and,ih.2,List.mem_cons]
        intro x
        exact ⟨Or.inr,fun t => t.elim (fun e => e.symm ▸ ((ih.2 a).mp h)) id⟩
      · simp [add,h,ih.1,ih.2]
  suffices ∀ n : ℕ, ∃ f : ℕ →. List ℕ, Partrec f ∧ ∀ l (S : ℕ → Set ℕ),
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ w ∈ c (l,j), ∀ x, (x ∈ w ↔ x ∈ S j)) →
      ∃ v ∈ f l, v.Nodup ∧ ∀ x, (x ∈ v ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ x ∈ S j) from this 16
  intro n
  induction n with
  | zero =>
    refine ⟨_,(Computable.const ([] : List ℕ)).partrec, fun l S _ => ⟨[],Part.mem_some _,by simp⟩⟩
  | succ n ih =>
    obtain ⟨f,hf0,hs⟩ := ih
    let g := fun l => (f l).bind fun v => (c (l,n+1)).map fun w => fixL (v++w)
    have hg : Partrec g := by
      apply Partrec.bind hf0
      unfold Partrec₂
      apply Partrec.map (hc.comp (Computable.fst.pair (Computable.const (n+1))))
      exact (hf.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to_comp.to₂
    refine ⟨g,hg,fun l S h => ?_⟩
    obtain ⟨v,hv,_,hm⟩ := hs l S fun j a b => h j a (by omega)
    obtain ⟨w,hw,ht⟩ := h (n+1) (by omega) le_rfl
    refine ⟨_,Part.mem_bind hv (Part.mem_map (fun w => fixL (v++w)) hw),(ok _).1,fun x => ?_⟩
    rw [(ok _).2,List.mem_append,hm,ht]
    constructor
    · rintro (⟨j,hj,hk,hx⟩|hx)
      · exact ⟨j,hj,by omega,hx⟩
      · exact ⟨n+1,by omega,le_rfl,hx⟩
    · rintro ⟨j,hj,hk,hx⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inr hx
      · exact Or.inl ⟨j,hj,by omega,hx⟩
