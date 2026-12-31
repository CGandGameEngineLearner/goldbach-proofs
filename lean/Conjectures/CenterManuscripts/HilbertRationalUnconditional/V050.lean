import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V042
import Conjectures.CenterManuscripts.FieldBoundedRootTable

/- Uses the Goldbach archive, dependency closure a5abe33d3de7. The sharp height
bound supplies only a covering grid. Filtering on the exact field equation before
returning the list also handles negative bounds and the empty case. -/
open FieldSysCommon Polynomial
namespace HeightGrid
abbrev Input := (A × P) × ℤ

def radius (s : Input) : ℕ :=
  let d := s.1.1.length
  2^d * 3^(d * max 1 s.2.natAbs)

open Primrec in
lemma radiusP : Primrec radius := by
  have c : Primrec fun s : Input => s.1.1.length := list_length.comp (fst.comp fst)
  exact nat_mul.comp (RootC.powP.comp (const 2) c)
    (RootC.powP.comp (const 3) (nat_mul.comp c
      (nat_max.comp (const 1) (primrec_int_natAbs.comp snd))))

def square (w : List A) := w ×ˢ w

open Primrec in
lemma squareP : Primrec square := by
  have pair : Primrec₂ (fun (s : List A × A) (y : A) => (s.2,y)) :=
    ((snd.comp fst).pair snd).to₂
  exact list_flatMap Primrec.id (list_map fst pair).to₂

def grid (s : Input) (w : List A) :=
  (square w).filter fun p => evalZero s.1.1 s.1.2 p.1 p.2

open Computable in
lemma gridC : Computable₂ grid := by
  have c : Computable₂ (fun (t : Input × List A) (p : A × A) =>
      evalZero t.1.1.1 t.1.1.2 p.1 p.2) :=
    (evalZeroC.comp ((fst.comp (fst.comp (fst.comp fst))).pair
      ((snd.comp (fst.comp (fst.comp fst))).pair snd))).to₂
  exact (RootC.filterC (squareP.to_comp.comp snd) c).to₂

lemma mapPairs {U V : Type} (f : U → V) (l r : List U) :
    (l ×ˢ r).map (fun p => (f p.1,f p.2)) = (l.map f) ×ˢ (r.map f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.product_cons, List.map_cons, List.map_append,
      List.map_map, ih]; rfl

lemma dim {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hm : minpoly ℚ a = pol l) (ht : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Module.finrank ℚ K ≤ l.length := by
  let ha := IsIntegral.of_finite ℚ a
  let p := PowerBasis.ofAdjoinEqTop ha ht
  rw [Module.finrank_eq_card_basis p.basis, Fintype.card_fin]
  change (PowerBasis.ofAdjoinEqTop ha ht).dim ≤ _
  rw [PowerBasis.ofAdjoinEqTop_dim, hm]
  exact ((natDegree_lt_iff_degree_lt (by rw [← hm]; exact minpoly.ne_zero ha)).mpr
    (pol_degree_lt l)).le
end HeightGrid

open HeightGrid Conjectures.CenterManuscripts in
theorem Conjectures.CenterManuscripts.HighHeightList : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let bounded := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (b : ℤ) => ∀ u ∈ Z a p, max (NumberField.absLogHeight₁ u.1) (NumberField.absLogHeight₁ u.2) ≤ (b : ℝ); ∃ g : (A × P) × ℤ →. List (A × A), Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (p : P) (b : ℤ), bounded a p b → ∃ z ∈ g ((l,p),b), let w := z.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ (↑w.toFinset : Set (K × K)) = Z a p) := by
  classical
  intro A P pol valid val Z bounded
  obtain ⟨F,cF,hF⟩ := FieldBoundedRootTable
  let arg : Input → A × ℕ := fun s => (s.1.1, radius s)
  have ca : Computable arg := ((Primrec.fst.comp Primrec.fst).pair radiusP).to_comp
  refine ⟨fun s => (F (arg s)).map (grid s), (cF.comp ca).map gridC, ?_⟩
  intro K _ _ a l h p b hb
  let s : Input := ((l,p),b)
  obtain ⟨w,hw,hnd,hr⟩ := hF K a l h (radius s)
  have covered (x : K) (hx : NumberField.absLogHeight₁ x ≤ (b : ℝ)) :
      x ∈ w.map (val a) := by
    obtain ⟨f,hf,hd,hc,he⟩ := HighHeightAnnihilator K x b hx
    have hd' := dim a h.1 h.2
    have hL : b.toNat ≤ b.natAbs := by omega
    have hN : 2 ^ Module.finrank ℚ K * 3 ^ (Module.finrank ℚ K * max 1 b.toNat)
        ≤ radius s := by
      change _ ≤ 2^l.length * 3^(l.length * max 1 b.natAbs)
      gcongr
    exact (hr x).mpr ⟨f,hf,hd.trans hN,fun j => (hc j).trans hN,he⟩
  refine ⟨grid s w, Part.mem_map _ hw, ?_, ?_⟩
  · apply List.Nodup.sublist (List.Sublist.map _ List.filter_sublist)
    unfold square
    rw [mapPairs]
    exact hnd.product hnd
  · ext u
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, grid, List.mem_filter]
    constructor
    · rintro ⟨⟨x,y⟩,⟨-,hy⟩,rfl⟩
      exact (evalZero_iff a h.1 p x y).mp hy
    · intro hu
      obtain ⟨hx,hy⟩ := max_le_iff.mp (hb u hu)
      obtain ⟨x,hx',ex⟩ := List.mem_map.mp (covered u.1 hx)
      obtain ⟨y,hy',ey⟩ := List.mem_map.mp (covered u.2 hy)
      have e : (val a x,val a y) = u := Prod.ext ex ey
      refine ⟨(x,y),⟨List.mem_product.mpr ⟨hx',hy'⟩,?_⟩,e⟩
      apply (evalZero_iff a h.1 p x y).mpr
      exact (show (val a x,val a y) ∈ Z a p from e.symm ▸ hu)
