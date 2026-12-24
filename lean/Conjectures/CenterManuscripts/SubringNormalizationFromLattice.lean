import Mathlib

import Conjectures.CenterManuscripts.FieldSystemVerification
open FieldSysCommon Computable
open scoped NumberField nonZeroDivisors
set_option maxHeartbeats 1500000 in
theorem Conjectures.CenterManuscripts.SubringNormalizationFromLattice : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let L := fun {K : Type} [Field K] [NumberField K] (s : Set K) => Submodule.span (NumberField.RingOfIntegers K) s; let W := fun {K : Type} [Field K] [NumberField K] (s : Set K) (n : ℕ) => {z : K | ∃ w : List K, w.length ≤ n ∧ (∀ t ∈ w, t ∈ s) ∧ w.prod = z}; (∀ (K : Type) [Field K] [NumberField K], ∀ (s : Finset K) (x : K) (d : ℕ), 0 < d → IsIntegral ℤ ((d : K)*x) → (x ∈ Algebra.adjoin ℤ ((↑s : Set K) ∪ {z : K | IsIntegral ℤ z}) ↔ x ∈ L (W (↑s : Set K) (d * Module.finrank ℚ K)))) → (∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (x : A), ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ L (S a s))) → (∃ f : A × B × ℕ →. B, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (n : ℕ), ∃ w ∈ f (l,s,n), S a w = W (S a s) n) → (∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ x : A, ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ O a s))) := by
  classical
  intro AA P po valid value Z B T S R O L W depth lattice words
  obtain ⟨f,cf,hf⟩ := lattice
  obtain ⟨g,cg,hg⟩ := words
  let X := A × List A × A
  let num (m : ℕ) : A := (List.range m).foldr (fun _ r => addA [1] r) []
  have cn : Computable num :=
    foldC Primrec.list_range.to_comp (const []) (b := fun _ p => addA [1] p.2)
      (addAC.comp (const _) (snd.comp snd)).to₂
  let test (t : X) (n : ℕ) := f (t.1,[[1]],mulA (num n.succ) t.2.2)
  have ct : Partrec₂ test := cf.comp ((fst.comp fst).pair ((const [[1]]).pair
    (mulAC.comp (cn.comp (Primrec.succ.to_comp.comp snd)) (snd.comp (snd.comp fst)))))
  let deg (l : A) := (canon (l,[])).length
  have cd : Computable deg := list_length.comp (canonC.comp (Computable.id.pair (const [])))
  let go (t : X) (n : ℕ) := g (t.1,t.2.1,n.succ * deg t.1)
  have cgo : Partrec₂ go := cg.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    (Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp snd) (cd.comp (fst.comp fst)))))
  let solve (t : X) (w : List A) := f (t.1,w,t.2.2)
  have cs : Partrec₂ solve := cf.comp ((fst.comp fst).pair (snd.pair (snd.comp (snd.comp fst))))
  let run (t : X) := ((Nat.rfind (test t)).bind (go t)).bind (solve t)
  refine ⟨run,((Partrec.rfind ct).bind cgo).bind cs,?_⟩
  intro K _ _ a l hl s hs x
  let t : X := (l,s,x)
  have cast (n : ℕ) : val a (num n) = n := by
    have add (w : List ℕ) (b : A) :
        val a (w.foldr (fun _ r => addA [1] r) b) = (w.length : K) + val a b := by
      induction w with
      | nil => simp
      | cons i w hw =>
        rw [List.foldr_cons,val_addA,hw,show val a [1] = 1 by simp [val,pol]]
        simp; ring
    unfold num
    rw [add]
    simp [val,pol]
  have unit (y : K) : y ∈ L (S a [[1]]) ↔ IsIntegral ℤ y := by
    have hs1 : S a [[1]] = ({1} : Set K) := by
      ext z
      simp [S,value,po,eq_comm]
    rw [hs1]
    change y ∈ Submodule.span (𝓞 K) ({1} : Set K) ↔ _
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c,rfl⟩
      change IsIntegral ℤ ((c : K) * 1)
      rw [mul_one]
      exact c.2
    · intro h
      refine ⟨⟨y,h⟩,?_⟩
      exact mul_one y
  have ts (n : ℕ) : ∃ b ∈ test t n, b = true ↔ IsIntegral ℤ ((n.succ : K) * val a x) := by
    obtain ⟨b,hb,h⟩ := hf K a l hl [[1]] (mulA (num n.succ) x)
    refine ⟨b,hb,h.trans ?_⟩
    rw [unit]
    change IsIntegral ℤ (val a (mulA _ _)) ↔ _
    rw [val_mulA,cast]
  have hex : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : K) * val a x) := by
    obtain ⟨⟨b,⟨c,i,hi,rfl⟩⟩,hc⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) (val a x)
    have hn : i ≠ 0 := nonZeroDivisors.ne_zero hi
    have hh : IsIntegral ℤ ((i : K) * val a x) := by
      have he : (i : K) * val a x = (b : K) := by
        simpa [mul_comm,← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K] using hc
      rw [he]
      exact b.2
    refine ⟨i.natAbs,Int.natAbs_pos.mpr hn,?_⟩
    rcases le_total 0 i with h|h
    · simpa [← Int.cast_natCast (R := K),Int.natCast_natAbs,abs_of_nonneg h] using hh
    · simpa [← Int.cast_natCast (R := K),Int.natCast_natAbs,abs_of_nonpos h] using hh.neg
  obtain ⟨d,hd,hint⟩ := hex
  have dom : (Nat.rfind (test t)).Dom := by
    apply Nat.rfind_dom.mpr
    obtain ⟨b,hb,he⟩ := ts (d-1)
    rw [show (d-1).succ = d by omega] at he
    refine ⟨d-1,(he.mpr hint) ▸ hb,?_⟩
    intro m _
    obtain ⟨b,hb,_⟩ := ts m
    exact hb.1
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨b,hb,he⟩ := ts n
  have hin := he.mp (Part.mem_unique hb (Nat.rfind_spec hn))
  have hdeg : deg l = Module.finrank ℚ K := by
    refine (canon_spec a hl.1 []).2.trans ?_
    change (po l).natDegree = _
    rw [← hl.1]
    exact (Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp
      (IntermediateField.adjoin_eq_top_iff.mpr hl.2)
  obtain ⟨w,hw,hw'⟩ := hg K a l hl s (n.succ * deg l)
  obtain ⟨r,hr,hr'⟩ := hf K a l hl w x
  refine ⟨r,Part.mem_bind (Part.mem_bind hn hw) hr,hr'.trans ?_⟩
  rw [hw',hdeg]
  simpa [S,O] using (depth K (s.map (value a)).toFinset (value a x) n.succ (Nat.succ_pos _) hin).symm
