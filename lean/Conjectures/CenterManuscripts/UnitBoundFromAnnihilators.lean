import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable
import Conjectures.CenterManuscripts.UnitBoxEnumeration


theorem Conjectures.CenterManuscripts.UnitBoundFromAnnihilators : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let small := fun (n : ℕ) (v : A) => v.length ≤ n ∧ ∀ z ∈ v, z.num.natAbs ≤ n ∧ z.den ≤ n; let roots := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ n ∧ (∀ j, (f.coeff j).natAbs ≤ n) ∧ Polynomial.aeval x f = 0; (∃ B : A × A →. ℕ, Partrec B ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ n ∈ B (l,b), ∀ x : K, U x → U (1-x) → roots x n) → (∃ B : A × A →. ℕ, Partrec B ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ n ∈ B (l,b), ∀ x : K, U x → U (1-x) → ∃ v : A, small n v ∧ val a v = x)) := by
  classical
  intro A P pol valid val Z small roots h
  obtain ⟨B,cB,hB⟩ := h
  obtain ⟨T,cT,hT⟩ := Conjectures.CenterManuscripts.FieldBoundedRootTable
  obtain ⟨E,cE,hE⟩ := Conjectures.CenterManuscripts.UnitBoxEnumeration
  have mem : PrimrecRel (fun x : List ℚ => fun w : List (List ℚ) => x ∈ w) := by
    have ex : PrimrecRel (fun w : List (List ℚ) => fun x => ∃ y ∈ w, y = x) :=
      PrimrecRel.exists_mem_list Primrec.eq
    exact (ex.comp Primrec.snd Primrec.fst).of_eq (by intro z; simp)
  have sub : PrimrecRel (fun w : List (List ℚ) => fun u : List (List ℚ) => ∀ v ∈ w, v ∈ u) :=
    PrimrecRel.forall_mem_list mem
  let test (w : List A) (n : ℕ) := decide (∀ v ∈ w, v ∈ E n)
  have ct : Computable₂ test :=
    (sub.decide.to_comp.comp Computable.fst (cE.comp Computable.snd)).to₂
  let bound := fun w => Nat.rfind (fun n => Part.some (test w n))
  have cb : Partrec bound := Partrec.rfind ct.partrec₂
  have cover (w : List A) : ∃ k ∈ bound w, ∀ v ∈ w, small k v := by
    let k := (w.map List.length).sum + (w.flatten.map (fun z => z.num.natAbs + z.den)).sum
    have yes : test w k = true := by
      apply decide_eq_true
      intro v hv
      apply ((hE k).2 v).mpr
      have le (s : List ℕ) (u : ℕ) (hu : u ∈ s) : u ≤ s.sum := by
        induction s with
        | nil => simp at hu
        | cons x xs ih =>
          simp only [List.sum_cons]
          rcases List.mem_cons.mp hu with rfl|hh
          · omega
          · have := ih hh; omega
      refine ⟨(le _ _ (List.mem_map_of_mem (f := List.length) hv)).trans (Nat.le_add_right _ _), ?_⟩
      intro z hz
      have t := le _ _ (List.mem_map_of_mem (f := fun z : ℚ => z.num.natAbs + z.den)
        (List.mem_flatten.mpr ⟨v,hv,hz⟩))
      unfold k
      omega
    obtain ⟨j,hj,_⟩ := Nat.rfind_min' (p := fun n => test w n) (m := k) yes
    have ok : test w j = true := (Part.mem_some_iff.mp (Nat.rfind_spec hj)).symm
    exact ⟨j,hj,fun v hv => ((hE j).2 v).mp (of_decide_eq_true ok v hv)⟩
  let lookup := fun x : A × A => (B x).bind fun n => T (x.1,n)
  have c : Partrec lookup := Partrec.bind (g := fun x n => T (x.1,n)) cB
    (cT.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine ⟨fun x => (lookup x).bind bound, Partrec.bind (g := fun _ w => bound w)
    c (cb.comp Computable.snd).to₂, ?_⟩
  intro K inst nf a l b hl hb hi U
  obtain ⟨n,hn,hroot⟩ := hB K a l b hl hb hi
  obtain ⟨w,hw,_,he⟩ := hT K a l hl n
  obtain ⟨k,hk,smallw⟩ := cover w
  refine ⟨k, Part.mem_bind_iff.mpr ⟨w,Part.mem_bind_iff.mpr ⟨n,hn,hw⟩,hk⟩,?_⟩
  intro x hx hy
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp ((he x).mpr (hroot x hx hy))
  exact ⟨v,smallw v hv,ev⟩

