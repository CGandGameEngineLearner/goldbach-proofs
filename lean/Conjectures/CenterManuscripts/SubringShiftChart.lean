import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification

-- Power-basis arithmetic from the verified FieldSystemVerification module.
open FieldSysCommon Computable
set_option maxHeartbeats 1200000 in

theorem Conjectures.CenterManuscripts.SubringShiftChart : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); ∃ f : A × C × List A × ℕ →. C, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (c : C) (v : List A) (m : ℕ), good a c → v.length = c.2.2.length → 0 < m → ∃ d ∈ f (l,c,v,m), good a d ∧ d.1 = c.1 ∧ U a d = U a c ∧ ∀ u ∈ U a c, φ a d u = ((φ a c u).zip (v.map (val a))).map (fun t => (t.1-t.2)/(m : K))) := by
  classical
  intro AA PP po valid value Z C ev U φ good
  let scale (v : A) (p : P) : P := p.map fun t => (mulA v t.1,t.2)
  have cs : Computable₂ scale :=
    mapC snd ((mulAC.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂
  let num (m : ℕ) : A := (List.range m).foldr (fun _ r => addA [1] r) []
  have cn : Computable num :=
    foldC Primrec.list_range.to_comp (const []) (b := fun _ p => addA [1] p.2)
      (addAC.comp (const _) (snd.comp snd)).to₂
  let shift (p : P) (gs : List P) (v : List A) :=
    (List.range gs.length).map fun i =>
      gs.getD i [] ++ scale (mulA [-1] (v.getD i [])) p
  let src := A × C × List A × ℕ
  let F (t : src) : C :=
    (t.2.1.1,scale (num t.2.2.2) t.2.1.2.1,shift t.2.1.2.1 t.2.1.2.2 t.2.2.1)
  have cf : Computable F := by
    have cp : Computable (fun t : src => t.2.1.2.1) := fst.comp (snd.comp (fst.comp snd))
    have cg : Computable (fun t : src => t.2.1.2.2) := snd.comp (snd.comp (fst.comp snd))
    have cv : Computable (fun t : src => t.2.2.1) := fst.comp (snd.comp snd)
    exact (fst.comp (fst.comp snd)).pair ((cs.comp (cn.comp (snd.comp (snd.comp snd))) cp).pair
      (mapC (Primrec.list_range.to_comp.comp (list_length.comp cg))
        (list_append.comp ((Primrec.list_getD []).to_comp.comp (cg.comp fst) snd)
          (cs.comp (mulAC.comp (const [-1]) ((Primrec.list_getD []).to_comp.comp (cv.comp fst) snd))
            (cp.comp fst))).to₂))
  refine ⟨_,cf,?_⟩
  intro K _ _ a l hl c v m hgood len pos
  have mul (b : A) (p : P) (u : K × K) : ev a u (scale b p) = val a b * ev a u p := by
    change ((scale b p).map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum =
      val a b * (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum
    induction p with
    | nil => simp [scale]
    | cons t p ih =>
      simp only [scale,List.map_cons,List.sum_cons,val_mulA] at *
      rw [ih,mul_add]; ring
  have cast (n : ℕ) : val a (num n) = n := by
    induction n with
    | zero => simp [num,val,pol]
    | succ n ih =>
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
  let d := F (l,c,v,m)
  have nz : (m : K) ≠ 0 := by exact_mod_cast pos.ne'
  have den (u) : ev a u d.2.1 = m * ev a u c.2.1 := by
    change ev a u (scale (num m) c.2.1) = _
    rw [mul,cast]
  have ze : Z a d.2.1 = Z a c.2.1 := by
    ext u
    change ev a u d.2.1 = 0 ↔ ev a u c.2.1 = 0
    simp [den,nz]
  have dom : U a d = U a c := by unfold U; rw [ze]
  have hit (u : K × K) (hu : u ∈ U a c) :
      φ a d u = ((φ a c u).zip (v.map (val a))).map (fun t => (t.1-t.2)/(m : K)) := by
    have ne : ev a u c.2.1 ≠ 0 := hu.2
    unfold φ
    change (shift c.2.1 c.2.2 v).map (fun g => ev a u g / ev a u d.2.1) = _
    apply List.ext_getElem
    · simp [shift,len]
    · intro i hi hi'
      have li : i < c.2.2.length := by simpa [shift] using hi
      have lv : i < v.length := len.symm ▸ li
      have app (p q : P) : ev a u (p ++ q) = ev a u p + ev a u q := by
        simp [ev,List.sum_append]
      simp only [shift,List.getElem_map,List.getElem_range,List.getElem_zip,den]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem li,
        List.getElem?_eq_getElem lv,Option.getD_some,app,mul,val_mulA,
        show val a [-1] = -1 by simp [val,pol]]
      field_simp
      <;> ring
  refine ⟨d,Part.mem_some _,⟨?_,?_⟩,rfl,dom,hit⟩
  · rw [ze]; exact hgood.1
  · rw [dom]
    intro u hu w hw eq
    rw [hit u hu,hit w hw] at eq
    apply hgood.2 hu hw
    apply List.ext_getElem
    · simp [φ]
    · intro i hi hj
      have li : i < v.length := by simpa [len,φ] using hi
      have hi' : i < (((φ a c u).zip (v.map (val a))).map (fun t => (t.1-t.2)/(m : K))).length := by
        simp [hi,li]
      have e := List.getElem_of_eq eq hi'
      simp only [List.getElem_map,List.getElem_zip] at e
      exact sub_left_inj.mp ((div_left_inj' nz).mp e)
