import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Vandermonde
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateDegrees

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.Relabel
/-! # Relabelling invariance and passage to arbitrary vertex types -/

noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Graph
open D7.Edges

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} (e : G ≃g H)

def transport (S : Span G) : Span H :=
  ⟨S.1.comap e.symm, fun {_ _} h => e.symm.map_adj_iff.mp (S.2 h)⟩

lemma undo (S : Span G) : transport e.symm (transport e S) = S := by
  apply Subtype.ext
  apply SimpleGraph.ext
  funext u v
  change S.1.Adj (e.symm (e u)) (e.symm (e v)) = S.1.Adj u v
  rw [e.symm_apply_apply,e.symm_apply_apply]

def spanIso : Span G ≃ Span H where
  toFun := transport e
  invFun := transport e.symm
  left_inv := undo e
  right_inv := undo e.symm

def restricted (S : Span G) : S.1 ≃g (transport e S).1 where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change S.1.Adj (e.symm (e u)) (e.symm (e v)) ↔ S.1.Adj u v
    rw [e.symm_apply_apply,e.symm_apply_apply]

variable [Fintype A] [Fintype B]

lemma iso_region (x : A) : (region G x).map e.toEquiv.toEmbedding = region H (e x) := by
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [Finset.mem_map_equiv,mem_region,mem_region]
  change G.Reachable x (e.symm (e z)) ↔ _
  rw [e.symm_apply_apply,SimpleGraph.Iso.reachable_iff]

def liftBlocks : Finset A ↪ Finset B :=
  ⟨Finset.map e.toEquiv.toEmbedding,Finset.map_injective _⟩

lemma iso_blocks : (blocks G).map (liftBlocks e) = blocks H := by
  ext s
  rw [Finset.mem_map,mem_blocks]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨x,rfl⟩ := (mem_blocks G).mp ht
    exact ⟨e x,(iso_region e x).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨_,(mem_blocks G).mpr ⟨x,rfl⟩,iso_region e x⟩

include e in
theorem iso_profile : profile G = profile H := by
  unfold profile sizes
  rw [← iso_blocks e,Finset.map_val,Multiset.map_map]
  have eh : Finset.card ∘ (liftBlocks e) = Finset.card := by
    funext s
    exact Finset.card_map _
  rw [eh]

include e in
theorem iso_invariant : invariant G = invariant H := by
  unfold invariant
  apply Fintype.sum_equiv (spanIso e)
  intro S
  exact congrArg (fun p => ({p} : Data)) (iso_profile (restricted e S))

/-- Presentation by two families of rooted branches on a distinguished edge. -/
def Presents {A : Type} (G : SimpleGraph A) {n : ℕ} (s t : Multiset (Shape n)) :=
  Nonempty (G ≃g (whole s t).graph)

theorem transport_recovery {n : ℕ} {s t u v : Multiset (Shape n)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (inv : invariant G = invariant H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) := by
  obtain ⟨p⟩ := g
  obtain ⟨q⟩ := h
  rw [iso_invariant p,iso_invariant q] at inv
  obtain ⟨r⟩ := recover_graph s t u v pool inv
  exact ⟨recover_sides s t u v pool inv,⟨(p.trans r).trans q.symm⟩⟩

end D7.Graph
end

-- Original module D7.PowerSums
/-!
# Ordinary component monomials, with or without the forest sign

We work in the polynomial ring on formal power sums. The signed form
uses the tree sign determined by the number of components. The
inclusion-exclusion identification with proper colourings is a separate
step in the manuscript.
-/

noncomputable section
open scoped Classical
open SimpleGraph MvPolynomial
namespace D7.Power
open D7.Cuts D7.Edges D7.Graph

abbrev Ring := MvPolynomial ℕ ℤ

def term (parts : Part) : Ring := (parts.map MvPolynomial.X).prod

lemma term_eq (parts : Part) :
    term parts = monomial (Multiset.toFinsupp parts) 1 := by
  induction parts using Multiset.induction_on with
  | empty => simp [term,monomial_zero']
  | cons i s ih =>
    rw [term, Multiset.map_cons, Multiset.prod_cons, ← term, ih, MvPolynomial.X,
      monomial_mul_monomial,one_mul,←Multiset.singleton_add, map_add,Multiset.toFinsupp_singleton]

def encode (w : Part → ℤ) : Data →+ Ring where
  toFun d := (d.map fun p => MvPolynomial.C (w p) * term p).sum
  map_zero' := by simp
  map_add' := by simp

theorem multiplicity (d : Data) (w : Part → ℤ) (p : Part) :
    (encode w d).coeff (Multiset.toFinsupp p) = (d.count p : ℤ) * w p := by
  induction d using Multiset.induction_on with
  | empty => simp
  | cons q d ih =>
    have e : encode w (q ::ₘ d) = MvPolynomial.C (w q) * term q + encode w d := by
      simp [encode]
    rw [e,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,term_eq,C_mul_monomial,mul_one,coeff_monomial,
      Multiset.count_cons]
    simp only [AddEquiv.apply_eq_iff_eq]
    by_cases h : q=p
    · subst q
      simp
      ring
    · simp [h,Ne.symm h]

def signs (n : ℕ) (p : Part) : ℤ := (-1)^(n-p.card)

theorem no_sign_loss {d e : Data} {m n : ℕ}
    (h : encode (signs m) d = encode (signs n) e) : d=e := by
  apply Multiset.ext.mpr
  intro p
  have eq := congrArg (fun f : Ring => f.coeff (Multiset.toFinsupp p)) h
  change (encode _ d).coeff _ = (encode _ e).coeff _ at eq
  rw [multiplicity,multiplicity] at eq
  simpa [signs,Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs eq

theorem no_loss : Function.Injective (encode (fun _ => 1)) := by
  intro d e h
  apply Multiset.ext.mpr
  intro p
  have eq := congrArg (fun f : Ring => f.coeff (Multiset.toFinsupp p)) h
  simpa only [multiplicity, mul_one, Int.natCast_inj] using eq

variable {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B)

def ordinary : Ring := ∑ S : Span G, term (profile S.1)
def signed : Ring :=
  ∑ S : Span G, MvPolynomial.C (signs (Fintype.card A) (profile S.1)) * term (profile S.1)

lemma encoded (w : Part → ℤ) : encode w (invariant G) =
    ∑ S : Span G, MvPolynomial.C (w (profile S.1)) * term (profile S.1) := by
  unfold invariant
  rw [map_sum]
  simp [encode]

lemma unsigned_read : encode (fun _ => 1) (invariant G) = ordinary G := by
  simpa [ordinary] using encoded G (fun _ => 1)

lemma signed_read : encode (signs (Fintype.card A)) (invariant G) = signed G :=
  encoded G _

/-- Allocation is invariant under a relabelling and an exchange of endpoints. -/
theorem edge_separation {n : ℕ} {s t u v : Multiset (Shape n)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (p : ordinary G = ordinary H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) := by
  rw [←unsigned_read,←unsigned_read] at p
  exact transport_recovery g h pool (no_loss p)

/-- Edge separation for the height-two branch presentation used at diameter seven. -/
theorem diameter_seven {s t u v : Multiset (Shape 2)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (p : signed G = signed H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) := by
  rw [←signed_read,←signed_read] at p
  exact transport_recovery g h pool (no_sign_loss p)

end D7.Power
end

-- Original module D7.Palette
/-!
# Recovering formal power sums from all finite palettes

Give several colours the same rational weight. The multiplicities
are initially arbitrary natural numbers. Polynomial identity extends
them to rationals and a finite Vandermonde matrix then realizes every
required list of moments, including index zero if it occurs.
-/

noncomputable section
open MvPolynomial
namespace D7.Palette

def moment {ι : Type} [Fintype ι] (w : ι → ℚ) (j : ℕ) := ∑ i, w i ^ j
def sign (j : ℕ) : ℚ := (-1)^(j-1)

def probe {ι : Type} [Fintype ι] (w : ι → ℚ) : Power.Ring →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (fun j => sign j * moment w j)

def node {n : ℕ} (i : Fin n) : ℚ := (i.val:ℚ)+1

def coordinates {n : ℕ} (w : Fin n → ℚ) (j : ℕ) :=
  sign j * ∑ i, node i ^ j * w i

def interpolate (n : ℕ) : Power.Ring →+* MvPolynomial (Fin n) ℚ :=
  eval₂Hom (Int.castRingHom _) (fun j =>
    C (sign j) * ∑ i : Fin n, C (node i ^ j) * X i)

lemma substitution {n : ℕ} (w : Fin n → ℚ) :
    (eval w).comp (interpolate n) =
      eval₂Hom (Int.castRingHom ℚ) (coordinates w) := by
  apply ringHom_ext' (RingHom.ext_int _ _)
  intro i
  simp only [RingHom.comp_apply,interpolate,eval₂Hom_X',map_mul,map_sum,eval_C,eval_X,coordinates]

lemma repeated {n : ℕ} (m : Fin n → ℕ) :
    (eval (fun i => (m i:ℚ))).comp (interpolate n) =
      probe (fun p : (Σ i, Fin (m i)) => node p.1) := by
  rw [substitution]
  unfold probe
  congr 1
  funext j
  unfold coordinates moment
  rw [Fintype.sum_sigma]
  simp [mul_comm]

theorem extend (p q : Power.Ring)
    (h : ∀ (ι : Type) [Fintype ι] (w : ι → ℚ), probe w p = probe w q) (n : ℕ) :
    interpolate n p = interpolate n q := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℚ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro w hw
  have hm (i : Fin n) : ∃ m : ℕ, (m : ℚ) = w i := hw i (Set.mem_univ i)
  choose m hm using hm
  rw [← funext hm]
  change ((eval _).comp (interpolate n)) p = ((eval _).comp (interpolate n)) q
  rw [repeated]
  exact h _ _

open Matrix in
theorem solve (n : ℕ) (x : ℕ → ℚ) :
    ∃ w : Fin n → ℚ, ∀ i : ℕ, i<n → coordinates w i = x i := by
  let M := (vandermonde (node (n:=n)))ᵀ
  have hu : IsUnit M.det := by
    unfold M
    rw [det_transpose,isUnit_iff_ne_zero,det_vandermonde_ne_zero_iff]
    intro i j hij
    exact Fin.ext (Nat.cast_injective (add_right_cancel hij : (i.val:ℚ)=j.val))
  let v : Fin n → ℚ := fun i => sign i.val * x i.val
  let w := M⁻¹ *ᵥ v
  have he : M *ᵥ w = v := by
    rw [show w=M⁻¹ *ᵥ v from rfl, mulVec_mulVec,mul_nonsing_inv M hu, one_mulVec]
  refine ⟨w,fun i hi => ?_⟩
  have e := congrFun he (⟨i,hi⟩ : Fin n)
  have eq : ∑ j, node j ^ i * w j = sign i * x i := by
    simpa only [M,v,mulVec,dotProduct,transpose_apply,vandermonde_apply] using e
  have sq : sign i * sign i = 1 := by
    unfold sign
    rw [←mul_pow,neg_one_mul,neg_neg,one_pow]
  rw [coordinates,eq,←mul_assoc,sq,one_mul]

theorem separates (p q : Power.Ring)
    (h : ∀ (ι : Type) [Fintype ι] (w : ι → ℚ), probe w p = probe w q) : p=q := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply MvPolynomial.funext
  intro x
  let n := (p.vars ∪ q.vars).sup id + 1
  obtain ⟨w,hw⟩ := solve n x
  have agree (r : Power.Ring) (inc : r.vars ⊆ p.vars ∪ q.vars) :
      eval x (MvPolynomial.map (Int.castRingHom ℚ) r) = eval w (interpolate n r) := by
    rw [eval_map]
    change (eval₂Hom _ x) r = ((eval w).comp (interpolate n)) r
    rw [substitution]
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    exact (hw i (Nat.lt_succ_of_le (Finset.le_sup (f:=id) (inc hi)))).symm
  rw [agree p Finset.subset_union_left,agree q Finset.subset_union_right,extend p q h]

end D7.Palette
end

-- Original module D7.Colourings
/-!
# Weighted proper colourings, with one root colour specified

The sum runs over all assignments to the vertices. An assignment with
a monochromatic edge has weight zero. The bridge removes exactly the
assignments with matching endpoint colours.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Colours
open D7.Graph

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι]

def proper (G : SimpleGraph A) (f : A → ι) := ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v

def contribution (G : SimpleGraph A) (w : ι → ℚ) (f : A → ι) :=
  if proper G f then ∏ v, w (f v) else 0

def csf (G : SimpleGraph A) (w : ι → ℚ) := ∑ f, contribution G w f

def atRoot (G : SimpleGraph A) (a : A) (w : ι → ℚ) (c : ι) (f : A → ι) :=
  if f a = c then contribution G w f else 0

def fixed (G : SimpleGraph A) (a : A) (w : ι → ℚ) (c : ι) := ∑ f, atRoot G a w c f

lemma all_colours (G : SimpleGraph A) (a : A) (w : ι → ℚ) :
    ∑ c, fixed G a w c = csf G w := by
  unfold fixed csf
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ (fun f => ?_)
  exact Fintype.sum_ite_eq (f a) (fun _ => contribution G w f)

omit [Fintype A] [Fintype B] [Fintype ι] in
lemma proper_glue (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (f : A ⊕ B → ι) :
    proper (glue G H a b true) f ↔
      proper G (f ∘ inl) ∧ proper H (f ∘ inr) ∧ f (inl a) ≠ f (inr b) := by
  constructor
  · intro h
    exact ⟨fun {x y} e => h (u:=inl x) (v:=inl y) e,
      fun {x y} e => h (u:=inr x) (v:=inr y) e, h ⟨rfl,rfl,rfl⟩⟩
  · rintro ⟨hg,hh,ne⟩ (x|x) (y|y) e
    · exact hg (u:=x) (v:=y) e
    · obtain ⟨_,rfl,rfl⟩ := e
      exact ne
    · obtain ⟨_,rfl,rfl⟩ := e
      exact ne.symm
    · exact hh (u:=x) (v:=y) e

omit [Fintype ι] in
lemma term_glue (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (w : ι → ℚ) (c : ι) (f : A ⊕ B → ι) :
    atRoot (glue G H a b true) (inl a) w c f =
    atRoot G a w c (f ∘ inl) *
      (contribution H w (f ∘ inr)-atRoot H b w c (f ∘ inr)) := by
  unfold atRoot contribution
  rw [proper_glue,Fintype.prod_sum_type]
  by_cases ha : f (inl a)=c
  · subst c
    by_cases he : f (inl a)=f (inr b)
    · simp [Function.comp_def,he]
    · by_cases hg : proper G (f ∘ inl) <;> by_cases hh : proper H (f ∘ inr) <;>
        simp [hg,hh,he,Ne.symm he]
  · simp [ha]

lemma fixed_glue (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B)
    (w : ι → ℚ) (c : ι) :
    fixed (glue G H a b true) (inl a) w c =
      fixed G a w c * (csf H w - fixed H b w c) := by
  calc
    _ = ∑ p : (A → ι) × (B → ι), atRoot G a w c p.1 *
            (contribution H w p.2 - atRoot H b w c p.2) := by
      unfold fixed
      let : DecidableEq (A ⊕ B) := fun u v => Classical.propDecidable (u=v)
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B ι)
      exact term_glue G H a b w c
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,csf,fixed]

lemma fixed_one (w : ι → ℚ) (c : ι) : fixed one.graph one.root w c = w c := by
  have proper_one (f : Unit → ι) : proper (⊥ : SimpleGraph Unit) f :=
    fun {_ _} h => False.elim h
  change fixed (⊥ : SimpleGraph Unit) () w c = _
  unfold fixed
  calc
    _ = ∑ i : ι, if i=c then w i else 0 := by
      let : DecidableEq Unit := fun u v => Classical.propDecidable (u=v)
      apply Fintype.sum_equiv (Equiv.funUnique Unit ι)
      intro f
      simp [atRoot,contribution,proper_one]
    _ = _ := Fintype.sum_ite_eq' c w

lemma csf_iso {G : SimpleGraph A} {H : SimpleGraph B} (e : G ≃g H)
    (w : ι → ℚ) : csf G w = csf H w := by
  unfold csf
  apply Fintype.sum_equiv (Equiv.arrowCongr e.toEquiv (Equiv.refl ι))
  intro f
  let g := f ∘ e.symm
  have eg (v : A) : g (e v) = f v := by simp [g]
  have hp : proper G f ↔ proper H g := by
    constructor
    · intro h x y adj
      exact h (e.symm.map_adj_iff.mpr adj)
    · intro h x y adj
      simpa only [eg] using h (e.map_adj_iff.mpr adj)
  have he : (∏ v, w (f v)) = ∏ v, w (g v) :=
    Fintype.prod_equiv e.toEquiv _ _ (fun v => congrArg w (eg v).symm)
  change contribution G w f = contribution H w g
  simp only [contribution, hp,he]

end D7.Colours
end

-- Original module D7.Bridge
/-!
# From equality of ordinary proper-colouring polynomials to edge allocation

The proof conditions the proper-colouring sum on the colour of the root.
The contribution of a retained edge is negative. Summing over the root
colour closes its component and recovers the corresponding power sum.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Colours
open D7.Palette D7.Cuts D7.Edges D7.Graph

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def marked (c : ι) (r : Record) : ℚ :=
  (-1)^r.extra * (w c)^(r.extra+1) * probe w (Power.term r.closed)

lemma term_add (p s : Part) : Power.term (p+s) = Power.term p * Power.term s := by
  simp only [Power.term, Multiset.map_add,Multiset.prod_add]

lemma close_factor (r : Record) :
    probe w (Power.term (close r)) =
      (-1)^r.extra * moment w (r.extra+1) * probe w (Power.term r.closed) := by
  rw [close,← Multiset.singleton_add,term_add,map_mul]
  have h (j : ℕ) : Power.term {j} = MvPolynomial.X j := by simp [Power.term]
  rw [h]
  simp only [probe,MvPolynomial.eval₂Hom_X',sign,Nat.add_sub_cancel]

lemma sum_marked (r : Record) : ∑ c, marked w c r = probe w (Power.term (close r)) := by
  rw [close_factor]
  simp only [marked,moment,Finset.sum_mul,Finset.mul_sum]

lemma join_marked (c : ι) (u v : Record) :
    marked w c (join u v) + marked w c (dropEdge u v) =
      marked w c u * (probe w (Power.term (close v)) - marked w c v) := by
  simp only [marked,join,dropEdge,term_add,map_mul,pow_add,pow_one]
  ring

def view (t : Table) : ℚ := (t.map (fun r => probe w (Power.term (close r)))).sum
def coloured (c : ι) (t : Table) : ℚ := (t.map (marked w c)).sum

lemma view_eq (t : Table) : view w t = ∑ c, coloured w c t := by
  induction t with
  | nil => simp [coloured,view]
  | cons r t ih =>
    unfold view coloured at *
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,sum_marked]

lemma probe_table (t : Table) :
    probe w (Power.encode (fun _ => 1) (data t)) = view w t := by
  induction t with
  | nil => simp [data,view]
  | cons r t ih =>
    have eq : data (r::t) = close r ::ₘ data t := rfl
    have step : view w (r::t) = probe w (Power.term (close r)) + view w t := by
      simp [view]
    rw [step,eq,← Multiset.singleton_add,map_add,map_add,ih]
    simp [Power.encode]

lemma sum_expand {α : Type} (l : List α) (f : Record → ℚ) (g : α → Table) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

lemma sum_difference {α : Type} (l : List α) (f g : α → ℚ) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

lemma coloured_graft (s t : Table) (c : ι) :
    coloured w c (graft s t) = coloured w c s * (view w t - coloured w c t) := by
  simp only [coloured,graft,sum_expand,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,join_marked,List.sum_map_mul_left,sum_difference,
    List.sum_map_mul_right,view]

def Agrees (G : Pointed) (t : Table) : Prop :=
  ∀ c, fixed G.graph G.root w c = coloured w c t

lemma forget {G : Pointed} {t : Table} (h : Agrees w G t) :
    csf G.graph w = view w t := by
  rw [← all_colours _ G.root,view_eq]
  exact Fintype.sum_congr _ _ h

lemma agree_leaf : Agrees w one leaf := by
  intro c
  rw [fixed_one]
  simp [coloured,marked,leaf,Power.term]

lemma agree_step {G H : Pointed} {s t : Table} (hg : Agrees w G s) (hh : Agrees w H t) :
    Agrees w (attach G H) (graft s t) := by
  intro c
  change fixed (glue G.graph H.graph G.root H.root true) (Sum.inl G.root) w c = _
  rw [fixed_glue, hg c, hh c, forget w hh, coloured_graft]

lemma agree_build (n : ℕ) (h : ∀ s : Shape n, Agrees w (realize n s) (rooted n s))
    (l : List (Shape n)) : Agrees w (build (realize n) l) (sprout (rooted n) l) := by
  induction l with
  | nil => exact agree_leaf w
  | cons a l ih => exact agree_step w ih (h a)

lemma agree_realize (n : ℕ) (s : Shape n) : Agrees w (realize n s) (rooted n s) := by
  induction n with
  | zero => exact agree_leaf w
  | succ n ih => exact agree_build w n ih (Multiset.toList s)

lemma agree_half {n : ℕ} (s : Multiset (Shape n)) :
    Agrees w (half s) (centre s) :=
  agree_build w n (agree_realize w n) s.toList

theorem expansion {n : ℕ} (s t : Multiset (Shape n)) :
    csf (whole s t).graph w = probe w (Power.ordinary (whole s t).graph) := by
  rw [←Power.unsigned_read,all_subgraphs,cutTable,probe_table]
  exact forget w (agree_step w (agree_half w s) (agree_half w t))

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

theorem on_presentation {n : ℕ} {s t : Multiset (Shape n)} (g : Presents G s t) :
    csf G w = probe w (Power.ordinary G) := by
  obtain ⟨e⟩ := g
  rw [csf_iso e,←Power.unsigned_read,iso_invariant e,Power.unsigned_read,expansion]

/-- Equality on all finite palettes with independently chosen rational weights. -/
def SameCSF {A B : Type} [Fintype A] [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B) :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ℚ), csf G w = csf H w

theorem ordinary_iff {n m : ℕ} {s t : Multiset (Shape n)} {u v : Multiset (Shape m)}
    (g : Presents G s t) (h : Presents H u v) :
    SameCSF G H ↔ Power.ordinary G = Power.ordinary H := by
  constructor
  · intro eq
    apply separates
    intro I _ x
    rw [←on_presentation x g,←on_presentation x h]
    exact eq I x
  · intro eq I _ x
    rw [on_presentation x g,on_presentation x h,eq]

/-- General allocation at a distinguished edge. -/
theorem separate_edge {n : ℕ} {s t u v : Multiset (Shape n)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (eq : SameCSF G H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) :=
  Power.edge_separation G H g h pool ((ordinary_iff g h).mp eq)

/-- In the diameter-seven application both forests have height at most two. -/
theorem separate_central_edge {s t u v : Multiset (Shape 2)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (eq : SameCSF G H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) :=
  separate_edge g h pool eq

end D7.Colours
end

-- Original module D7.CentralEdge
/-!
# An unoriented distinguished edge, using polynomial equality

Finite-variable chromatic symmetric polynomials are defined by summing
the monomials of all proper assignments. The isomorphism in the conclusion
takes the specified edge to the specified edge, allowing a reversal.
-/

noncomputable section
open scoped Classical
open SimpleGraph MvPolynomial
namespace D7
open Edges Graph Colours

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

/-- The ordinary chromatic symmetric function in the first n variables. -/
def chromatic (G : SimpleGraph A) (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ f : A → Fin n, if proper G f then ∏ v, MvPolynomial.X (f v) else 0

def EqualChromatic (G : SimpleGraph A) (H : SimpleGraph B) :=
  ∀ n : ℕ, chromatic G n = chromatic H n

lemma palette_value (G : SimpleGraph A) {n : ℕ} (w : Fin n → ℚ) :
    eval₂Hom (Int.castRingHom ℚ) w (chromatic G n) = csf G w := by
  unfold chromatic csf
  rw [map_sum]
  apply Fintype.sum_congr
  intro f
  by_cases hp : proper G f
  · simp [hp,contribution,map_prod]
  · simp [hp,contribution]

lemma change_palette (G : SimpleGraph A) {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℚ) (e : I ≃ J) : csf G w = csf G (w ∘ e.symm) := by
  unfold csf
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl A) e)
  intro f
  have hp : proper G (e ∘ f) ↔ proper G f := by
    constructor
    · intro h u v a same
      exact h a (congrArg e same)
    · intro h u v a same
      exact h a (e.injective same)
  change contribution G w f = contribution G (w ∘ e.symm) (e ∘ f)
  simp [contribution,hp]

theorem palette_iff : EqualChromatic G H ↔ SameCSF G H := by
  constructor
  · intro he I _ w
    rw [change_palette G w (Fintype.equivFin I), change_palette H w (Fintype.equivFin I),
        ← palette_value, ← palette_value,he]
  · intro he n
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    apply MvPolynomial.funext
    intro w
    rw [eval_map,eval_map]
    exact (palette_value G w).trans ((he _ w).trans (palette_value H w).symm)

theorem cut_iff {n m : ℕ} {s t : Multiset (Shape n)} {u v : Multiset (Shape m)}
    (g : Presents G s t) (h : Presents H u v) :
    EqualChromatic G H ↔ Power.ordinary G = Power.ordinary H :=
  palette_iff.trans (ordinary_iff g h)

def leftEnd {n : ℕ} (s t : Multiset (Shape n)) : (whole s t).V := Sum.inl (half s).root
def rightEnd {n : ℕ} (s t : Multiset (Shape n)) : (whole s t).V := Sum.inr (half t).root

def AtEdge (G : SimpleGraph A) (a b : A) {n : ℕ} (s t : Multiset (Shape n)) :=
  ∃ e : G ≃g (whole s t).graph, e a = leftEnd s t ∧ e b = rightEnd s t

omit [Fintype A] in
lemma is_edge {a b : A} {n : ℕ} {s t : Multiset (Shape n)}
    (g : AtEdge G a b s t) : G.Adj a b := by
  obtain ⟨e,ha,hb⟩ := g
  apply e.map_adj_iff.mp
  rw [ha,hb]
  exact ⟨rfl,rfl,rfl⟩

theorem allocation {n : ℕ} {s t u v : Multiset (Shape n)}
    {a b : A} {c d : B} (g : AtEdge G a b s t) (h : AtEdge H c d u v)
    (pool : s+t=u+v) (eq : EqualChromatic G H) :
    ∃ e : G ≃g H,
      (s=u ∧ t=v ∧ e a=c ∧ e b=d) ∨ (s=v ∧ t=u ∧ e a=d ∧ e b=c) := by
  obtain ⟨p,pa,pb⟩ := g
  obtain ⟨q,qc,qd⟩ := h
  have hg : Presents G s t := ⟨p⟩
  have hh : Presents H u v := ⟨q⟩
  rcases (separate_edge hg hh pool (palette_iff.mp eq)).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨p.trans q.symm,Or.inl ⟨rfl,rfl,?_,?_⟩⟩
    · rw [RelIso.trans_apply,pa,←qc,q.symm_apply_apply]
    · rw [RelIso.trans_apply,pb,←qd,q.symm_apply_apply]
  · let r : (whole s t).graph ≃g (whole t s).graph :=
      flip (half s).graph (half t).graph (half s).root (half t).root true
    have l : r (leftEnd s t) = rightEnd t s := rfl
    have r' : r (rightEnd s t) = leftEnd t s := rfl
    refine ⟨(p.trans r).trans q.symm,Or.inr ⟨rfl,rfl,?_,?_⟩⟩
    · rw [RelIso.trans_apply,RelIso.trans_apply,pa,l,←qd,q.symm_apply_apply]
    · rw [RelIso.trans_apply,RelIso.trans_apply,pb,r',←qc,q.symm_apply_apply]

/-- The central-edge step at diameter seven. The recovery of the common
branch pool from the chromatic invariant is a separate hypothesis. -/
theorem central_edge {s t u v : Multiset (Shape 2)}
    {a b : A} {c d : B} (g : AtEdge G a b s t) (h : AtEdge H c d u v)
    (pool : s+t=u+v) (eq : EqualChromatic G H) :
    ∃ e : G ≃g H,
      (s=u ∧ t=v ∧ e a=c ∧ e b=d) ∨ (s=v ∧ t=u ∧ e a=d ∧ e b=c) :=
  allocation g h pool eq

end D7
end

-- Original module D7.RootedIso
/-!
# Rooted presentations and the independence of child order
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Geometry
open Graph Edges

def Same (P Q : Pointed) : Prop :=
  ∃ e : P.graph ≃g Q.graph, e P.root=Q.root

lemma same_refl (P : Pointed) : Same P P := ⟨RelIso.refl _,rfl⟩

lemma same_trans {P Q R : Pointed} (a : Same P Q) (b : Same Q R) : Same P R := by
  obtain ⟨e,h⟩ := a
  obtain ⟨f,k⟩ := b
  exact ⟨e.trans f,by rw [RelIso.trans_apply,h,k]⟩

def joinIso {P Q R S : Pointed} (f : P.graph ≃g R.graph) (g : Q.graph ≃g S.graph)
    (a : f P.root=R.root) (b : g Q.root=S.root) :
    (attach P Q).graph ≃g (attach R S).graph where
  toEquiv := Equiv.sumCongr f.toEquiv g.toEquiv
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact f.map_adj_iff
    · change (true=true ∧ f x=R.root ∧ g y=S.root) ↔ (true=true ∧ x=P.root ∧ y=Q.root)
      rw [←a,←b,f.injective.eq_iff,g.injective.eq_iff]
    · change (true=true ∧ f y=R.root ∧ g x=S.root) ↔ (true=true ∧ y=P.root ∧ x=Q.root)
      rw [←a,←b,f.injective.eq_iff,g.injective.eq_iff]
    · exact g.map_adj_iff

lemma join_left {P Q R S : Pointed} (f : P.graph ≃g R.graph) (g : Q.graph ≃g S.graph)
    (a : f P.root=R.root) (b : g Q.root=S.root) :
    joinIso f g a b (inl P.root)=inl R.root := congrArg inl a

lemma join_right {P Q R S : Pointed} (f : P.graph ≃g R.graph) (g : Q.graph ≃g S.graph)
    (a : f P.root=R.root) (b : g Q.root=S.root) :
    joinIso f g a b (inr Q.root)=inr S.root := congrArg inr b

lemma same_attach {P Q R S : Pointed} (a : Same P R) (b : Same Q S) :
    Same (attach P Q) (attach R S) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨joinIso f g h k,join_left f g h k⟩

def swapEquiv (A B C : Type) : ((A ⊕ B) ⊕ C) ≃ ((A ⊕ C) ⊕ B) :=
  (Equiv.sumAssoc A B C).trans
    ((Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm B C)).trans (Equiv.sumAssoc A C B).symm)

def swapIso (P Q R : Pointed) :
    (attach (attach P Q) R).graph ≃g (attach (attach P R) Q).graph where
  toEquiv := swapEquiv P.V Q.V R.V
  map_rel_iff' := by
    rintro ((x|x)|x) ((y|y)|y)
    · rfl
    · change (true=true ∧ inl x = (inl P.root : P.V ⊕ R.V) ∧ y=Q.root) ↔
        (true=true ∧ x=P.root ∧ y=Q.root)
      simp
    · change (true=true ∧ x=P.root ∧ y=R.root) ↔
        (true=true ∧ inl x = (inl P.root : P.V ⊕ Q.V) ∧ y=R.root)
      simp
    · change (true=true ∧ inl y = (inl P.root : P.V ⊕ R.V) ∧ x=Q.root) ↔
        (true=true ∧ y=P.root ∧ x=Q.root)
      simp
    · rfl
    · change (true=true ∧ inr y = (inl P.root : P.V ⊕ R.V) ∧ x=Q.root) ↔
        (true=true ∧ inr x = (inl P.root : P.V ⊕ Q.V) ∧ y=R.root)
      simp
    · change (true=true ∧ y=P.root ∧ x=R.root) ↔
        (true=true ∧ inl y = (inl P.root : P.V ⊕ Q.V) ∧ x=R.root)
      simp
    · change (true=true ∧ inr x = (inl P.root : P.V ⊕ R.V) ∧ y=Q.root) ↔
        (true=true ∧ inr y = (inl P.root : P.V ⊕ Q.V) ∧ x=R.root)
      simp
    · rfl

theorem build_perm {I : Type} (f : I → Pointed) {xs ys : List I} (h : xs.Perm ys) :
    Same (build f xs) (build f ys) := by
  induction h with
  | nil => exact same_refl _
  | cons x _ ih => exact same_attach ih (same_refl (f x))
  | swap x y t => exact ⟨swapIso (build f t) (f x) (f y),rfl⟩
  | trans _ _ a b => exact same_trans a b

lemma add_child {k : ℕ} (s : Multiset (Shape k)) (v : Shape k) :
    Same (attach (half s) (realize k v)) (half (v ::ₘ s)) := by
  have h : List.Perm (v :: s.toList) (v ::ₘ s).toList := by
    rw [←Multiset.coe_eq_coe]
    rw [Multiset.coe_toList]
    change v ::ₘ (s.toList : Multiset (Shape k)) = v ::ₘ s
    rw [Multiset.coe_toList]
  exact build_perm (realize k) h

end D7.Geometry
end

-- Original module D7.JoinMetric
/-!
# Exact graph distances across a single joining edge

An integer-valued function increasing by at most one at every step
gives a lower bound on the length of a walk. Use the distance from
one chosen vertex on its half, then the bridge and the distance from
the opposite root on the other half.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph

lemma walk_bound {V : Type} {G : SimpleGraph V} (f : V → ℕ)
    (step : ∀ u v, G.Adj u v → f v ≤ f u + 1) {x y : V} (p : G.Walk x y) :
    f y ≤ f x + p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    rw [Walk.length_cons]
    have e := step _ _ h
    omega

lemma bound {V : Type} {G : SimpleGraph V} (hg : G.Connected) (f : V → ℕ)
    (step : ∀ u v, G.Adj u v → f v ≤ f u + 1) (x y : V) :
    f y ≤ f x + G.dist x y := by
  obtain ⟨p,e⟩ := hg.exists_walk_length_eq_dist x y
  rw [←e]
  exact walk_bound f step p

lemma step_dist {A : Type} {G : SimpleGraph A} (x : A) {y z : A} (h : G.Adj y z) :
    G.dist x z ≤ G.dist x y + 1 := by
  have e := h.diff_dist_adj (u:=x)
  omega

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} {a : A} {b : B}

lemma left_connected (hc : (glue G H a b true).Connected) : G.Connected := by
  have : Nonempty A := ⟨a⟩
  exact ⟨fun x y => (left_iff G H a b true x y).mp (hc.preconnected _ _)⟩

lemma right_connected (hc : (glue G H a b true).Connected) : H.Connected := by
  have : Nonempty B := ⟨b⟩
  exact ⟨fun x y => (right_iff G H a b true x y).mp (hc.preconnected _ _)⟩

def measure (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B) (x : A) :
    A ⊕ B → ℕ
  | inl u => G.dist x u
  | inr v => G.dist x a + 1 + H.dist b v

lemma measure_step (x : A) (u v : A ⊕ B) (h : (glue G H a b true).Adj u v) :
    measure G H a b x v ≤ measure G H a b x u + 1 := by
  cases u with
  | inl u =>
    cases v with
    | inl v => exact step_dist x (G:=G) h
    | inr v =>
      obtain ⟨_,rfl,rfl⟩ := h
      simp [measure]
  | inr u =>
    cases v with
    | inl v =>
      obtain ⟨_,rfl,rfl⟩ := h
      simp [measure]
      omega
    | inr v =>
      have e := step_dist b (G:=H) (y:=u) (z:=v) h
      simp only [measure]
      omega

lemma left_dist (hc : (glue G H a b true).Connected) (x y : A) :
    (glue G H a b true).dist (inl x) (inl y) = G.dist x y := by
  let f : G →g glue G H a b true := ⟨inl,fun h => h⟩
  have lo := bound hc _ (measure_step x) (inl x) (inl y)
  simp only [measure,dist_self,zero_add] at lo
  exact le_antisymm (f.dist_le ((left_connected hc).preconnected x y)) lo

lemma right_dist (hc : (glue G H a b true).Connected) (x y : B) :
    (glue G H a b true).dist (inr x) (inr y) = H.dist x y := by
  let f := flip G H a b true
  rw [←f.dist_eq]
  exact left_dist (f.connected_iff.mp hc) x y

theorem cross_dist (hc : (glue G H a b true).Connected) (x : A) (y : B) :
    (glue G H a b true).dist (inl x) (inr y) = G.dist x a + 1 + H.dist b y := by
  have lo := bound hc _ (measure_step x) (inl x) (inr y)
  simp only [measure,dist_self,zero_add] at lo
  refine le_antisymm ?_ lo
  have h := hc.dist_triangle (u:=inl x) (v:=inl a) (w:=inr b)
  have h' := hc.dist_triangle (u:=inl x) (v:=inr b) (w:=inr y)
  have e : (glue G H a b true).dist (inl a) (inr b) = 1 :=
    dist_eq_one_iff_adj.mpr ⟨rfl,rfl,rfl⟩
  rw [left_dist hc,e] at h
  rw [right_dist hc] at h'
  omega

end D7.Geometry
end

-- Original module D7.Bisect
/-!
# Cutting an actual finite tree at an edge

The two parts are the induced graphs on a component after deleting
the edge and on its complement. Joining them gives the original graph
with both endpoints specified.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph

variable {A : Type} {G : SimpleGraph A} {a b : A}

def near (G : SimpleGraph A) (a b : A) := (G.deleteEdges {s(a,b)}).Reachable a

lemma far (ht : G.IsTree) (hab : G.Adj a b) : ¬near G a b b :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hab)

lemma only_edge (ht : G.IsTree) (hab : G.Adj a b)
    {x y : A} (hx : near G a b x) (hy : ¬near G a b y) :
    G.Adj x y ↔ x=a ∧ y=b := by
  constructor
  · intro h
    have e : s(x,y)=s(a,b) := by
      by_contra ne
      exact hy (hx.trans (deleteEdges_adj.mpr ⟨h,ne⟩).reachable)
    rcases Sym2.eq_iff.mp e with h₁ | h₂
    · exact h₁
    · exact (far ht hab (h₂.1 ▸ hx)).elim
  · rintro ⟨rfl,rfl⟩
    exact hab

def recombine (ht : G.IsTree) (hab : G.Adj a b) :
    glue (G.induce {x | near G a b x}) (G.induce {x | ¬near G a b x})
      ⟨a,Reachable.rfl⟩ ⟨b,far ht hab⟩ true ≃g G where
  toEquiv := Equiv.sumCompl (near G a b)
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact induce_adj.symm
    · change G.Adj x.val y.val ↔ true=true ∧ x=⟨a,_⟩ ∧ y=⟨b,_⟩
      rw [only_edge ht hab x.property y.property,eq_self_iff_true,true_and,Subtype.ext_iff,Subtype.ext_iff]
    · change G.Adj x.val y.val ↔ true=true ∧ y=⟨a,_⟩ ∧ x=⟨b,_⟩
      rw [adj_comm,only_edge ht hab y.property x.property,eq_self_iff_true,true_and,
        Subtype.ext_iff,Subtype.ext_iff]
    · exact induce_adj.symm

variable [Fintype A]

theorem bisect (ht : G.IsTree) (hab : G.Adj a b) :
    ∃ (P Q : Pointed) (e : (attach P Q).graph ≃g G),
      e (inl P.root)=a ∧ e (inr Q.root)=b ∧ P.graph.IsTree ∧ Q.graph.IsTree ∧
      Fintype.card P.V + Fintype.card Q.V = Fintype.card A := by
  let L : Set A := {x | near G a b x}
  let R : Set A := {x | ¬near G a b x}
  let P : Pointed := ⟨L,G.induce L,⟨a,Reachable.rfl⟩⟩
  let Q : Pointed := ⟨R,G.induce R,⟨b,far ht hab⟩⟩
  let e : (attach P Q).graph ≃g G := recombine ht hab
  have hc : (glue P.graph Q.graph P.root Q.root true).Connected :=
    e.connected_iff.mpr ht.connected
  refine ⟨P,Q,e,rfl,rfl,⟨left_connected hc,ht.isAcyclic.induce L⟩,
    ⟨right_connected hc,ht.isAcyclic.induce R⟩,?_⟩
  rw [←Fintype.card_sum]
  exact Fintype.card_congr e.toEquiv

end D7.Geometry
end

-- Original module D7.RootedHeight
/-!
# Any finite rooted tree with a distance bound has a shape

The height of the tree detached at a neighbour decreases by one.
The part containing the root still has the old height bound and
strictly fewer vertices. These are the two induction parameters.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph Edges

lemma next_on {A : Type} {G : SimpleGraph A} (ht : G.Connected) (x y : A)
    (h : 0<G.dist x y) : ∃ z, G.Adj x z ∧ G.dist x y=G.dist z y + 1 := by
  obtain ⟨p,hp⟩ := ht.exists_walk_length_eq_dist x y
  cases p with
  | nil => simp at h
  | @cons x z y e p =>
    have lo := dist_le p
    have hi := ht.dist_triangle (u:=x) (v:=z) (w:=y)
    rw [dist_eq_one_iff_adj.mpr e] at hi
    rw [Walk.length_cons] at hp
    exact ⟨z,e,by omega⟩

def Height (P : Pointed) (k : ℕ) := ∀ v, P.graph.dist P.root v ≤ k

def singleIso (P : Pointed) (h : ∀ v, v=P.root) : P.graph ≃g one.graph where
  toFun := fun _ => ()
  invFun := fun _ => P.root
  left_inv := fun x => (h x).symm
  right_inv := fun _ => rfl
  map_rel_iff' := by
    intro x y
    rw [h x,h y]
    exact iff_of_false one.graph.irrefl P.graph.irrefl

lemma single (P : Pointed) (h : ∀ v, v=P.root) : Same P one :=
  ⟨singleIso P h,rfl⟩

lemma source_height {S P Q : Pointed} {k : ℕ}
    (e : (attach P Q).graph ≃g S.graph) (a : e (inl P.root) = S.root)
    (ht : S.graph.IsTree) (hh : Height S (k+1)) : Height P (k+1) ∧ Height Q k := by
  have hc : (glue P.graph Q.graph P.root Q.root true).Connected :=
    e.connected_iff.mpr ht.connected
  constructor
  · intro v
    have h := hh (e (inl v))
    rw [←a] at h
    have h' := (e.dist_eq (inl P.root) (inl v)).ge.trans h
    exact (left_dist hc P.root v).ge.trans h'
  intro v
  have h := hh (e (inr v))
  rw [←a] at h
  have h' := (e.dist_eq (inl P.root) (inr v)).ge.trans h
  have hg : (attach P Q).graph.dist (inl P.root) (inr v) =
      P.graph.dist P.root P.root+1+Q.graph.dist Q.root v := cross_dist hc P.root v
  rw [hg,dist_self] at h'
  omega

lemma root_decomposition (k : ℕ)
    (ih : ∀ P : Pointed, P.graph.IsTree → Height P k →
          ∃ v : Shape k, Same P (realize k v)) (n : ℕ) :
    ∀ S : Pointed, Fintype.card S.V ≤ n → S.graph.IsTree → Height S (k+1) →
      ∃ s : Multiset (Shape k), Same S (half s) := by
  induction n with
  | zero =>
    intro S hs _ _
    have h := Fintype.card_pos_iff.mpr (show Nonempty S.V from ⟨S.root⟩)
    omega
  | succ n step =>
    intro S hs ht hh
    by_cases h : ∀ x, x=S.root
    · refine ⟨0,?_⟩
      rw [half,Multiset.toList_zero,build]
      exact single S h
    push Not at h
    obtain ⟨x,hx⟩ := h
    obtain ⟨b,hb,_⟩ := next_on ht.connected S.root x (ht.connected.pos_dist_of_ne hx.symm)
    obtain ⟨P,Q,e,a,_,hP,hQ,he⟩ := bisect ht hb
    obtain ⟨pa,qb⟩ := source_height e a ht hh
    have pos := Fintype.card_pos_iff.mpr (show Nonempty Q.V from ⟨Q.root⟩)
    obtain ⟨s,sp⟩ := step P (by omega) hP pa
    obtain ⟨v,vq⟩ := ih Q hQ qb
    have back : Same S (attach P Q) := ⟨e.symm,by rw [←a]; exact e.symm_apply_apply _⟩
    exact ⟨v ::ₘ s,same_trans back (same_trans (same_attach sp vq) (add_child s v))⟩

theorem encode (k : ℕ) (P : Pointed) (ht : P.graph.IsTree) (hh : Height P k) :
    ∃ v : Shape k, Same P (realize k v) := by
  induction k generalizing P with
  | zero =>
    refine ⟨(),single P (fun x => ?_)⟩
    exact (ht.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hh x))).symm
  | succ k ih =>
    exact root_decomposition k ih (Fintype.card P.V) P le_rfl ht hh

end D7.Geometry
end

-- Original module D7.Middle
/-!
# The middle of a diametral path

An odd diameter gives two adjacent vertices with witnesses on opposite
sides. Cutting there produces rooted trees of the required heights.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph

variable {V : Type} {G : SimpleGraph V}

lemma split_path (hc : G.Connected) (x y : V) (k : ℕ) (hk : k ≤ G.dist x y) :
    ∃ u, G.dist x u=k ∧ k+G.dist u y=G.dist x y := by
  induction k generalizing x with
  | zero => exact ⟨x,dist_self,zero_add _⟩
  | succ k ih =>
    obtain ⟨z,hz,he⟩ := next_on hc x y (by omega)
    obtain ⟨u,h1,h2⟩ := ih z (by omega)
    have a := hc.dist_triangle (u:=x) (v:=z) (w:=u)
    have b := hc.dist_triangle (u:=x) (v:=u) (w:=y)
    rw [dist_eq_one_iff_adj.mpr hz] at a
    exact ⟨u,by omega,by omega⟩

lemma middle (hc : G.Connected) (r : ℕ) (hd : G.diam=2*r+1) :
    ∃ a b x y, G.Adj a b ∧ G.dist x a=r ∧ G.dist x b=r+1 ∧
      G.dist a y=r+1 ∧ G.dist b y=r := by
  have : Nonempty V := hc.nonempty
  obtain ⟨x,y,h⟩ := exists_dist_eq_diam (G:=G)
  obtain ⟨a,hx,hy⟩ := split_path hc x y r (by omega)
  obtain ⟨b,adj,hb⟩ := next_on hc a y (by omega)
  have u := hc.dist_triangle (u:=x) (v:=a) (w:=b)
  have v := hc.dist_triangle (u:=x) (v:=b) (w:=y)
  rw [dist_eq_one_iff_adj.mpr adj] at u
  exact ⟨a,b,x,y,adj,hx,by omega,by omega,by omega⟩

variable {A B : Type} {L : SimpleGraph A} {R : SimpleGraph B} {a : A} {b : B}
    (e : glue L R a b true ≃g G) (hc : G.Connected)
include e hc

lemma closer_left (x : A) :
    G.dist (e (inl x)) (e (inl a)) = L.dist x a ∧
    G.dist (e (inl x)) (e (inr b)) = L.dist x a+1 := by
  have h := e.connected_iff.mpr hc
  rw [e.dist_eq,e.dist_eq,left_dist h,cross_dist h,dist_self,add_zero]
  exact ⟨rfl,rfl⟩

lemma closer_right (x : B) :
    G.dist (e (inr x)) (e (inl a)) = R.dist b x+1 ∧
    G.dist (e (inr x)) (e (inr b)) = R.dist b x := by
  have h := e.connected_iff.mpr hc
  rw [e.dist_eq,e.dist_eq,dist_comm,cross_dist h,right_dist h,dist_self,zero_add,dist_comm (u:=x)]
  omega

lemma witnesses {x y : V} {r : ℕ}
    (hx : G.dist x (e (inl a))=r) (hx' : G.dist x (e (inr b))=r+1)
    (hy : G.dist (e (inl a)) y=r+1) (hy' : G.dist (e (inr b)) y=r) :
    ∃ u v, L.dist u a=r ∧ R.dist b v=r := by
  rw [dist_comm] at hy hy'
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  cases u with
  | inr z =>
    have := closer_right e hc z
    omega
  | inl u =>
    cases v with
    | inl z =>
      have := closer_left e hc z
      omega
    | inr v =>
      exact ⟨u,v,(closer_left e hc u).1.symm.trans hx,
        (closer_right e hc v).2.symm.trans hy'⟩

lemma radius_bounds {r : ℕ} (hd : G.diam=2*r+1)
    (far : ∃ u v, L.dist u a=r ∧ R.dist b v=r) :
    (∀ x, L.dist a x≤r) ∧ (∀ y, R.dist b y≤r) := by
  have h := e.connected_iff.mpr hc
  have hn := ediam_ne_top_of_diam_ne_zero (by omega : G.diam≠0)
  obtain ⟨u,v,hu,hv⟩ := far
  constructor
  · intro x
    have hi := dist_le_diam hn (u:=e (inl x)) (v:=e (inr v))
    rw [e.dist_eq,cross_dist h,hv,dist_comm (u:=x)] at hi
    omega
  intro y
  have hi := dist_le_diam hn (u:=e (inl u)) (v:=e (inr y))
  rw [e.dist_eq,cross_dist h,hu] at hi
  omega

end D7.Geometry
end

-- Original module D7.CentreSet
/-!
# The two vertices of minimum eccentricity

Every vertex has eccentricity r + 1 plus its distance to the nearer
root. This identifies the center in Mathlib's graph metric.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph

variable {V A B : Type} {G : SimpleGraph V} {L : SimpleGraph A} {R : SimpleGraph B}
  {a : A} {b : B} (e : glue L R a b true ≃g G) (hc : G.Connected) {r : ℕ}
  (hd : G.diam=2*r+1) (far : ∃ u v, L.dist u a=r ∧ R.dist b v=r)

include e hc hd far

theorem eccentricity (x : A) : G.eccent (e (inl x)) = ↑(L.dist x a+1+r) := by
  have conn := e.connected_iff.mpr hc
  obtain ⟨left,right⟩ := radius_bounds e hc hd far
  obtain ⟨_,v,_,hv⟩ := far
  apply le_antisymm
  · rw [eccent_le_iff]
    intro w
    rw [← (hc.preconnected _ w).coe_dist_eq_edist,ENat.natCast_le_natCast]
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [e.dist_eq]
    cases z with
    | inl y =>
      rw [left_dist conn]
      have h := (left_connected conn).dist_triangle (u:=x) (v:=a) (w:=y)
      have := left y
      omega
    | inr y =>
      rw [cross_dist conn]
      have := right y
      omega
  have lo := edist_le_eccent (G:=G) (u:=e (inl x)) (v:=e (inr v))
  rw [←(hc.preconnected _ _).coe_dist_eq_edist,e.dist_eq,cross_dist conn,hv] at lo
  exact lo

lemma opposite (x : B) : G.eccent (e (inr x)) = ↑(R.dist x b+1+r) := by
  let g := (flip R L b a true).trans e
  have far' : ∃ v u, R.dist v b=r ∧ L.dist a u=r := by
    obtain ⟨u,v,hu,hv⟩ := far
    exact ⟨v,u,dist_comm.trans hv,dist_comm.trans hu⟩
  exact eccentricity g hc hd far' x

theorem radius : G.radius=↑(r+1) := by
  have : Nonempty V := hc.nonempty
  obtain ⟨u,h⟩ := exists_eccent_eq_radius (G:=G)
  apply le_antisymm
  · have hi := radius_le_eccent (G:=G) (u:=e (inl a))
    rw [eccentricity e hc hd far,dist_self] at hi
    simpa [Nat.add_comm] using hi
  obtain ⟨x,rfl⟩ := e.surjective u
  rw [←h]
  cases x with
  | inl x => rw [eccentricity e hc hd far,ENat.natCast_le_natCast]; omega
  | inr x => rw [opposite e hc hd far,ENat.natCast_le_natCast]; omega

theorem centre_set : G.center = {e (inl a),e (inr b)} := by
  have conn := e.connected_iff.mpr hc
  ext u
  obtain ⟨x,rfl⟩ := e.surjective u
  rw [mem_center_iff,radius e hc hd far,Set.mem_insert_iff,Set.mem_singleton_iff,
    e.injective.eq_iff,e.injective.eq_iff]
  cases x with
  | inl x =>
    rw [eccentricity e hc hd far,ENat.natCast_inj]
    simp only [inl.injEq,reduceCtorEq,or_false,←(left_connected conn).dist_eq_zero_iff]
    omega
  | inr x =>
    rw [opposite e hc hd far,ENat.natCast_inj]
    simp only [inr.injEq,reduceCtorEq,false_or,←(right_connected conn).dist_eq_zero_iff]
    omega

end D7.Geometry
end

-- Original module D7.Presentation
/-!
# Presentations at the center of a tree of odd diameter

If the diameter is 2n+3, the two rooted halves have height at most
n+1. The components hanging from their endpoints have height at most n.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph Edges

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A presentation includes the actual vertex labels of both centers. -/
structure Presentation (G : SimpleGraph V) (n : ℕ) where
  a : V
  b : V
  s : Multiset (Shape n)
  t : Multiset (Shape n)
  central : G.center = {a,b}
  edge : AtEdge G a b s t

theorem odd_diameter (ht : G.IsTree) (n : ℕ) (hd : G.diam=2*n+3) :
    G.radius=↑(n+2) ∧ Nonempty (Presentation G n) := by
  have h : G.diam=2*(n+1)+1 := by omega
  obtain ⟨a,b,x,y,hb,h1,h2,h3,h4⟩ := middle ht.connected (n+1) h
  obtain ⟨P,Q,e,ha,hb,hP,hQ,_⟩ := bisect ht hb
  let g : glue P.graph Q.graph P.root Q.root true ≃g G := e
  have ea : g (inl P.root)=a := ha
  have eb : g (inr Q.root)=b := hb
  rw [←ea] at h1 h3
  rw [←eb] at h2 h4
  have far := witnesses g ht.connected h1 h2 h3 h4
  have cen := centre_set g ht.connected h far
  rw [ea,eb] at cen
  obtain ⟨halfP,halfQ⟩ := radius_bounds g ht.connected h far
  obtain ⟨s,hs⟩ := encode (n+1) P hP halfP
  obtain ⟨t,ht'⟩ := encode (n+1) Q hQ halfQ
  change Multiset (Shape n) at s t
  change Same P (half s) at hs
  change Same Q (half t) at ht'
  obtain ⟨l,hl⟩ := hs
  obtain ⟨r,hr⟩ := ht'
  let f : (attach P Q).graph ≃g (whole s t).graph := joinIso l r hl hr
  have left : e.symm a = inl P.root := by rw [←ha]; exact e.symm_apply_apply _
  have right : e.symm b = inr Q.root := by rw [←hb]; exact e.symm_apply_apply _
  refine ⟨radius g ht.connected h far,⟨a,b,s,t,cen, e.symm.trans f,?_,?_⟩⟩
  · rw [RelIso.trans_apply,left]
    exact join_left l r hl hr
  rw [RelIso.trans_apply,right]
  exact join_right l r hl hr

theorem diameter_seven (ht : G.IsTree) (hd : G.diam=7) :
    G.radius=4 ∧ Nonempty (Presentation G 2) := by
  obtain ⟨h,p⟩ := odd_diameter ht 2 hd
  exact ⟨by norm_num at h; exact h,p⟩

end D7.Geometry
end

-- Original module D7.Anchor
/-!
# Pointed polynomials and uniqueness of a presentation

The open component is now used as an invariant of a graph with one
distinguished vertex. Knowing this polynomial at both ends determines
the ordered pair of branch multisets of any presentation. This step
uses the labelled graph, independently of the allocation argument.
-/

noncomputable section
open scoped Classical
open SimpleGraph Polynomial
namespace D7.Geometry
open Graph Edges Cuts

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

lemma record_unique {r s : Record} (he : r.extra = s.extra) (eq : close r = close s) :
    r=s := by
  obtain ⟨a,c⟩ := r
  obtain ⟨b,d⟩ := s
  change a=b at he
  subst b
  have e : c=d := (Multiset.cons_inj_right (a+1)).mp eq
  rw [e]

lemma record_iso (e : G ≃g H) (x : A) : record G x = record H (e x) := by
  apply record_unique
  · rw [record,record,←iso_region e,Finset.card_map]
  rw [close_record,close_record,iso_profile e]

def anchored (G : SimpleGraph A) (x : A) : P := q * response G x rootTerm

lemma anchored_iso (e : G ≃g H) (x : A) : anchored G x = anchored H (e x) := by
  rw [anchored,anchored]
  congr 1
  unfold response
  apply Fintype.sum_equiv (spanIso e)
  intro i
  exact congrArg rootTerm (record_iso (restricted e i) x)

variable {n : ℕ} {s t u v : Multiset (Shape n)} {a b : A}

def branchProduct (s : Multiset (Shape n)) : P := X * forest s

lemma anchored_value (s t : Multiset (Shape n)) :
    anchored (whole s t).graph (leftEnd s t) =
      rescale (branchProduct s * (branchProduct t + C y)) := by
  have e := fits_attach (fits_half s) (fits_half t) rootTerm
  change response (whole s t).graph (leftEnd s t) rootTerm =
    opened (graft (centre s) (centre t)) at e
  obtain ⟨_,a,_⟩ := centre_values s
  obtain ⟨m,b,_⟩ := centre_values t
  rw [anchored,e,opened_graft,m,mul_one,←mul_assoc,a,b,map_mul rescale (branchProduct s),map_add,rescale_C]
  rfl

lemma anchored_at (e : AtEdge G a b s t) :
    anchored G a = rescale (branchProduct s * (branchProduct t+C y)) := by
  obtain ⟨f,ha,_⟩ := e
  rw [anchored_iso f,ha,anchored_value]

omit [Fintype A] in
lemma reverse_edge (e : AtEdge G a b s t) : AtEdge G b a t s := by
  obtain ⟨f,ha,hb⟩ := e
  let g : (whole s t).graph ≃g (whole t s).graph :=
    flip (half s).graph (half t).graph (half s).root (half t).root true
  refine ⟨f.trans g,?_,?_⟩
  · rw [RelIso.trans_apply,hb]
    rfl
  rw [RelIso.trans_apply,ha]
  rfl

lemma branch_inj : Function.Injective (branchProduct (n:=n)) := by
  intro s t h
  exact forest_injective n (mul_left_cancel₀ (X_ne_zero : (X:P)≠0) h)

lemma positive_constant (s t : Multiset (Shape n)) :
    branchProduct s + branchProduct t + C y ≠ 0 := by
  intro eq
  have e := congrArg (eval 0) eq
  simp [branchProduct,y] at e

lemma unique_sides (h1 : branchProduct s*(branchProduct t+C y) =
                        branchProduct u*(branchProduct v+C y))
    (h2 : branchProduct t*(branchProduct s+C y) =
          branchProduct v*(branchProduct u+C y)) : s=u ∧ t=v := by
  have ne : (C y : P)≠0 := C_ne_zero.mpr (show y≠0 from X_ne_zero)
  have diff : branchProduct s - branchProduct u = branchProduct t - branchProduct v := by
    apply mul_left_cancel₀ ne
    linear_combination h1 - h2
  have hz : (branchProduct s-branchProduct u)*
      (branchProduct t+branchProduct u+C y)=0 := by
    linear_combination h1 + branchProduct u * diff
  have same := (mul_eq_zero.mp hz).resolve_right (positive_constant t u)
  exact ⟨branch_inj (sub_eq_zero.mp same),branch_inj (sub_eq_zero.mp (diff.symm.trans same))⟩

theorem fixed_edge (g : AtEdge G a b s t) (h : AtEdge G a b u v) : s=u ∧ t=v := by
  apply unique_sides
  · exact rescale_injective ((anchored_at g).symm.trans (anchored_at h))
  exact rescale_injective
    ((anchored_at (reverse_edge g)).symm.trans (anchored_at (reverse_edge h)))

end D7.Geometry
end

-- Original module D7.CanonicalPool
/-!
# The unassigned forest as a well-defined invariant of the graph

The edge endpoints are characterized by the center. Their two
rooted-branch lists are unique up to simultaneous reversal. Thus
the summed multiset is independent of all choices in a presentation.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Geometry
open Graph Edges

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} {n : ℕ}

lemma iso_eccentricity (e : G ≃g H) (x : A) : H.eccent (e x)=G.eccent x := by
  change (⨆ v, H.edist (e x) v) = ⨆ y, G.edist x y
  rw [←Equiv.iSup_comp e.toEquiv]
  exact iSup_congr (fun y => e.edist_eq x y)

lemma iso_radius (e : G ≃g H) : H.radius=G.radius := by
  rw [SimpleGraph.radius,SimpleGraph.radius,←Equiv.iInf_comp e.toEquiv]
  exact iInf_congr (fun y => iso_eccentricity e y)

lemma iso_centre (e : G ≃g H) (x : A) : e x ∈ H.center ↔ x ∈ G.center := by
  rw [mem_center_iff,mem_center_iff,iso_eccentricity,iso_radius e]

variable (e : G ≃g H) (u : Presentation G n) (v : Presentation H n)

lemma centre_order :
    (e u.a=v.a ∧ e u.b=v.b) ∨ (e u.a=v.b ∧ e u.b=v.a) := by
  have a := (iso_centre e u.a).mpr (by rw [u.central]; simp)
  have b := (iso_centre e u.b).mpr (by rw [u.central]; simp)
  rw [v.central,Set.mem_insert_iff,Set.mem_singleton_iff] at a b
  have ne := e.injective.ne (is_edge u.edge).ne
  rcases a with a|a <;> rcases b with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact (ne (a.trans b.symm)).elim

lemma push_edge : AtEdge H (e u.a) (e u.b) u.s u.t := by
  obtain ⟨f,ha,hb⟩ := u.edge
  exact ⟨e.symm.trans f,by rw [RelIso.trans_apply,e.symm_apply_apply,ha],
    by rw [RelIso.trans_apply,e.symm_apply_apply,hb]⟩

variable [Fintype A] [Fintype B]

omit [Fintype A] in
theorem iso_sides :
    (e u.a=v.a ∧ e u.b=v.b ∧ u.s=v.s ∧ u.t=v.t) ∨
    (e u.a=v.b ∧ e u.b=v.a ∧ u.s=v.t ∧ u.t=v.s) := by
  have h := push_edge e u
  rcases centre_order e u v with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb] at h
    exact Or.inl ⟨ha,hb,fixed_edge h v.edge⟩
  rw [ha,hb] at h
  exact Or.inr ⟨ha,hb,fixed_edge h (reverse_edge v.edge)⟩

omit [Fintype A] in
theorem iso_pool (e : G ≃g H) : u.s+u.t=v.s+v.t := by
  rcases iso_sides e u v with ⟨_,_,a,b⟩|⟨_,_,a,b⟩
  · rw [a,b]
  rw [a,b,add_comm]

/-- Outside the specified class the empty default carries no assertion. -/
def pool (G : SimpleGraph A) (n : ℕ) : Multiset (Shape n) :=
  if h : Nonempty (Presentation G n) then
    (Classical.choice h).s + (Classical.choice h).t
  else 0

omit [Fintype B] in
theorem pool_eq : pool G n = u.s+u.t := by
  rw [pool,dite_eq_left (show Nonempty (Presentation G n) from ⟨u⟩)]
  exact iso_pool _ u (RelIso.refl _)

theorem reduction (ht : G.IsTree) (ht' : H.IsTree)
    (hg : G.diam=2*n+3) (hh : H.diam=2*n+3) (he : EqualChromatic G H) :
    Nonempty (G ≃g H) ↔ pool G n = pool H n := by
  obtain ⟨p⟩ := (odd_diameter ht n hg).2
  obtain ⟨q⟩ := (odd_diameter ht' n hh).2
  rw [pool_eq p,pool_eq q]
  constructor
  · rintro ⟨f⟩
    exact iso_pool p q f
  intro same
  obtain ⟨f,_⟩ := allocation p.edge q.edge same he
  exact ⟨f⟩

theorem seven (ht : G.IsTree) (ht' : H.IsTree) (hg : G.diam=7) (hh : H.diam=7)
    (he : EqualChromatic G H) : Nonempty (G ≃g H) ↔ pool G 2 = pool H 2 :=
  reduction ht ht' hg hh he

end D7.Geometry
end

-- Original module D7.AllCuts
/-!
# From equality of ordinary chromatic symmetric functions to all cuts

The bound on the root distances can be taken from the finite vertex
set. No diameter or distinguished-edge condition is needed here.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Distance
open Graph Geometry Colours Palette Edges

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

lemma realize_probe {ι : Type} [Fintype ι] (w : ι → ℚ) (n : ℕ) (r : Shape n) :
    csf (realize n r).graph w = probe w (Power.ordinary (realize n r).graph) := by
  rw [←Power.unsigned_read,fits_data (fits_realize n r),probe_table]
  exact forget w (agree_realize w n r)

lemma tree_probe (ht : G.IsTree) {ι : Type} [Fintype ι] (w : ι → ℚ) :
    csf G w = probe w (Power.ordinary G) := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let P : Pointed := ⟨A,G,x⟩
  let k := Finset.univ.sup (G.dist x)
  have hh : Height P k := fun v => Finset.le_sup (f:=G.dist x) (Finset.mem_univ v)
  obtain ⟨r,e,_⟩ := Geometry.encode k P ht hh
  change G ≃g (realize k r).graph at e
  rw [csf_iso e,←Power.unsigned_read,iso_invariant e,Power.unsigned_read,realize_probe]

theorem cuts_iff (ht : G.IsTree) (ht' : H.IsTree) :
    EqualChromatic G H ↔ invariant G = invariant H := by
  rw [palette_iff]
  constructor
  · intro h
    apply Power.no_loss
    rw [Power.unsigned_read,Power.unsigned_read]
    apply separates
    intro ι _ w
    rw [←tree_probe ht,←tree_probe ht']
    exact h ι w
  intro h ι _ w
  rw [tree_probe ht,tree_probe ht',←Power.unsigned_read,←Power.unsigned_read,h]

end D7.Distance
end

-- Original module D7.PairScore
/-!
# Three statistics of a random cut

X marks a retained edge and 1-X a deleted edge. A record contributes
its mass, its open component size, and the sum of squared component
sizes. All contributions are polynomials with rational coefficients.
-/

noncomputable section
open scoped Classical
open SimpleGraph Polynomial
namespace D7.Distance
open Graph Geometry Cuts

abbrev Poly := ℚ[X]

def readWeight : Edges.P →+* Poly := (compRingHom (1-X)).comp (evalRingHom 0)

lemma kept : readWeight q = X := by
  change (eval 0 q).comp (1-X) = X
  rw [q,y',eval_sub,eval_one,eval_C,Edges.y,sub_comp,one_comp,X_comp]
  ring

lemma dropped : readWeight y' = 1-X := by
  change (eval 0 y').comp (1-X) = _
  rw [y',eval_C,Edges.y,X_comp]

def beta (r : Record) := readWeight (weight r)
def openSize (r : Record) : Poly := ↑r.extra+1
def squares (p : Part) : Poly := (p.map (fun k : ℕ => (k : Poly)^2)).sum
def rootMark (r : Record) := beta r * openSize r
def pairMark (r : Record) := beta r * squares (close r)

lemma squares_close (r : Record) : squares (close r) = openSize r^2 + squares r.closed := by
  simp [squares,close,openSize]

lemma squares_add (p s : Part) : squares (p+s) = squares p + squares s := by
  simp [squares]

lemma join_beta (r s : Record) : beta (join r s) = X * beta r * beta s := by
  simp only [beta,weight_join,map_mul,kept]

lemma drop_beta (r s : Record) : beta (dropEdge r s) = (1-X) * beta r * beta s := by
  simp only [beta,weight_drop,map_mul,dropped]

lemma mass_sum (r s : Record) :
    beta (join r s) + beta (dropEdge r s) = beta r * beta s := by
  rw [join_beta,drop_beta]
  ring

lemma root_sum (r s : Record) :
    rootMark (join r s)+rootMark (dropEdge r s) =
      rootMark r * beta s + X * beta r * rootMark s := by
  have e : openSize (join r s) = openSize r + openSize s := by
    simp only [openSize,join,Nat.cast_add,Nat.cast_one]
    ring
  rw [rootMark,rootMark,join_beta,drop_beta,e,
    show openSize (dropEdge r s)=openSize r from rfl,rootMark,rootMark]
  ring

lemma pair_sum (r s : Record) :
    pairMark (join r s) + pairMark (dropEdge r s) =
      pairMark r * beta s + beta r * pairMark s + 2*X * rootMark r * rootMark s := by
  simp only [pairMark,rootMark,join_beta,drop_beta]
  simp only [squares_close,openSize,join,dropEdge,
    squares_add,Nat.cast_add,Nat.cast_one]
  ring

def tally (p : Part) : Poly :=
  readWeight (keepMass p * y'^(p.card-1)) * squares p

lemma from_unmarked (r : Record) : pairMark r = tally (close r) := by
  simp only [pairMark,beta,tally,weight,close,keepMass,Multiset.map_cons,
    Multiset.prod_cons,Multiset.card_cons,Nat.add_sub_cancel]

def linear (f : Part → Poly) : Data →+ Poly where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by intros; simp

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

theorem pair_read (G : SimpleGraph A) (a : A) :
    response G a pairMark = linear tally (invariant G) := by
  rw [invariant,map_sum,response]
  apply Fintype.sum_congr
  intro S
  rw [from_unmarked,close_record]
  change _ = (({profile S.val} : Data).map tally).sum
  simp

lemma relabel (f : Record → Poly) (e : G ≃g H) (a : A) :
    response G a f = response H (e a) f := by
  unfold response
  apply Fintype.sum_equiv (spanIso e)
  intro i
  exact congrArg f (record_iso (restricted e i) a)

end D7.Distance
end

-- Original module D7.JoinCounts
/-!
# Recurrences for the distance enumerator and for pairs counted by cuts
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum Polynomial
namespace D7.Distance
open Graph Geometry Cuts

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}
  {a : A} {b : B}

def fromRoot (G : SimpleGraph A) (x : A) : Poly :=
  ∑ u : A, (X:Poly)^G.dist x u

def ordered (G : SimpleGraph A) : Poly := ∑ x, fromRoot G x

lemma from_iso (e : G ≃g H) (x : A) : fromRoot G x = fromRoot H (e x) := by
  unfold fromRoot
  apply Fintype.sum_equiv e.toEquiv
  intro i
  exact congrArg ((X:Poly)^·) (e.dist_eq x i).symm

lemma ordered_iso (e : G ≃g H) : ordered G = ordered H := by
  unfold ordered
  exact Fintype.sum_equiv e.toEquiv _ _ (from_iso e)

lemma from_left (hc : (glue G H a b true).Connected) (x : A) :
    fromRoot (glue G H a b true) (inl x) =
    fromRoot G x + ((X:Poly)^(G.dist a x) * X)*fromRoot H b := by
  rw [fromRoot,Fintype.sum_sum_type,fromRoot,fromRoot,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun y _ => by rw [left_dist hc])
  apply Finset.sum_congr rfl
  intro y _
  rw [cross_dist hc,dist_comm (u:=x),pow_add,pow_succ]

lemma from_right (hc : (glue G H a b true).Connected) (x : B) :
    fromRoot (glue G H a b true) (inr x) =
    fromRoot H x + ((X:Poly)^(H.dist b x) * X)*fromRoot G a := by
  let f := flip G H a b true
  rw [from_iso f]
  exact from_left (f.connected_iff.mp hc) x

theorem ordered_join (hc : (glue G H a b true).Connected) :
    ordered (glue G H a b true) = ordered G + ordered H + 2*X*fromRoot G a*fromRoot H b := by
  rw [ordered,Fintype.sum_sum_type]
  simp only [from_left hc,from_right hc,Finset.sum_add_distrib,
    ←Finset.sum_mul]
  unfold ordered fromRoot
  ring

theorem mass_join :
    response (glue G H a b true) (inl a) beta =
      response G a beta * response H b beta := by
  rw [joined_sum]
  simp only [response,mass_sum,←Finset.mul_sum,←Finset.sum_mul]

theorem root_join :
    response (glue G H a b true) (inl a) rootMark =
      response G a rootMark * response H b beta +
      X*response G a beta * response H b rootMark := by
  rw [joined_sum]
  simp only [response,root_sum,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum,←Finset.sum_mul]

theorem pairs_join :
    response (glue G H a b true) (inl a) pairMark =
      response G a pairMark * response H b beta +
      response G a beta * response H b pairMark +
      2*X*response G a rootMark * response H b rootMark := by
  rw [joined_sum]
  simp only [response,pair_sum,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum,←Finset.sum_mul]

def Correct (G : SimpleGraph A) (a : A) : Prop :=
  response G a beta=1 ∧ response G a rootMark=fromRoot G a ∧
    response G a pairMark=ordered G

lemma move (e : G ≃g H) (a : A) : Correct G a ↔ Correct H (e a) := by
  simp only [Correct,relabel _ e,from_iso e,ordered_iso e]

lemma correct_one : Correct one.graph one.root := by
  rw [Correct,fits_one beta,fits_one rootMark,fits_one pairMark]
  have hc : (Finset.univ : Finset one.V).card=1 := by exact Fintype.card_unit
  have zero (x y : one.V) : one.graph.dist x y=0 := by
    have same : x=y := Subsingleton.elim (α:=Unit) x y
    rw [same,dist_self]
  simp [leaf,beta,rootMark,pairMark,squares,close,weight,openSize,keepMass,
    ordered,fromRoot,zero,hc]

theorem attached (hc : (glue G H a b true).Connected)
    (h : Correct G a) (k : Correct H b) : Correct (glue G H a b true) (inl a) := by
  obtain ⟨ha,hb,hw⟩ := h
  obtain ⟨ka,kb,kw⟩ := k
  rw [Correct,mass_join,root_join,pairs_join,ha,hb,hw,ka,kb,kw,from_left hc,ordered_join hc]
  simp

end D7.Distance
end

-- Original module D7.Diameter
/-!
# Recovering the diameter and removing the second diameter hypothesis

The sum of squared component sizes counts ordered pairs in common
components. Its weighted average is exactly the distance polynomial
of the tree. This includes the diagonal entries at distance zero.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum Polynomial
namespace D7.Distance
open Graph Geometry

theorem count_induction (n : ℕ) :
    ∀ P : Pointed, Fintype.card P.V ≤ n → P.graph.IsTree → Correct P.graph P.root := by
  induction n with
  | zero =>
    intro P h _
    have hp := Fintype.card_pos_iff.mpr (show Nonempty P.V from ⟨P.root⟩)
    omega
  | succ n ih =>
    intro P h ht
    by_cases alone : ∀ x, x=P.root
    · exact (move (singleIso P alone) _).mpr correct_one
    push Not at alone
    obtain ⟨x,hx⟩ := alone
    obtain ⟨b,hb,_⟩ := next_on ht.connected P.root x (ht.connected.pos_dist_of_ne hx.symm)
    obtain ⟨L,R,e,he,_,hl,hr,hc⟩ := bisect ht hb
    have hp := Fintype.card_pos_iff.mpr (show Nonempty L.V from ⟨L.root⟩)
    have hq := Fintype.card_pos_iff.mpr (show Nonempty R.V from ⟨R.root⟩)
    have lc := ih L (by omega) hl
    have rc := ih R (by omega) hr
    let f : glue L.graph R.graph L.root R.root true ≃g P.graph := e
    have hh := attached (f.connected_iff.mpr ht.connected) lc rc
    have t := (move f (inl L.root)).mp hh
    change f (inl L.root)=P.root at he
    rwa [he] at t

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

theorem from_cuts (ht : G.IsTree) : ordered G = linear tally (invariant G) := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let P : Pointed := ⟨A,G,x⟩
  have hh : Correct G x := count_induction (Fintype.card A) P le_rfl ht
  exact hh.2.2.symm.trans (pair_read G x)

theorem distance_distribution (ht : G.IsTree) (ht' : H.IsTree) (he : EqualChromatic G H) :
    ordered G=ordered H := by
  rw [from_cuts ht,from_cuts ht',(cuts_iff ht ht').mp he]

lemma diameter_term (ht : G.IsTree) : 0 < (ordered G).coeff G.diam := by
  have : Nonempty A := ht.connected.nonempty
  obtain ⟨u,v,h⟩ := exists_dist_eq_diam (G:=G)
  simp only [ordered,fromRoot,finsetSum_coeff,coeff_X_pow]
  apply Finset.sum_pos'
  · intro x _
    apply Finset.sum_nonneg
    intro y _
    split <;> simp
  refine ⟨u,Finset.mem_univ _,Finset.sum_pos' ?_ ?_⟩
  · intro x _
    split <;> simp
  exact ⟨v,Finset.mem_univ _,by simp [h]⟩

lemma beyond (ht : G.IsTree) {k : ℕ} (hk : G.diam<k) : (ordered G).coeff k=0 := by
  have : Nonempty A := ht.connected.nonempty
  have hd := connected_iff_ediam_ne_top.mp ht.connected
  simp only [ordered,fromRoot,finsetSum_coeff,coeff_X_pow]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  exact ite_eq_right (lt_of_le_of_lt (dist_le_diam hd) hk).ne'

theorem diameter (ht : G.IsTree) (ht' : H.IsTree) (he : EqualChromatic G H) :
    G.diam=H.diam := by
  have e := distance_distribution ht ht' he
  rcases lt_trichotomy G.diam H.diam with h|h|h
  · have t := beyond ht h
    rw [e] at t
    exact False.elim ((diameter_term ht').ne' t)
  · exact h
  have t := beyond ht' h
  rw [←e] at t
  exact False.elim ((diameter_term ht).ne' t)

/-- Only the first tree carries a diameter assumption. -/
theorem odd_reduction {n : ℕ} (ht : G.IsTree) (ht' : H.IsTree)
    (hd : G.diam=2*n+3) (he : EqualChromatic G H) :
    Nonempty (G ≃g H) ↔ pool G n = pool H n :=
  reduction ht ht' hd ((diameter ht ht' he).symm.trans hd) he

theorem diameter_seven_reduction (ht : G.IsTree) (ht' : H.IsTree)
    (hd : G.diam=7) (he : EqualChromatic G H) :
    H.diam=7 ∧ G.radius=4 ∧ H.radius=4 ∧
    (Nonempty (G ≃g H) ↔ pool G 2 = pool H 2) := by
  have hh := (diameter ht ht' he).symm.trans hd
  exact ⟨hh,(Geometry.diameter_seven ht hd).1,(Geometry.diameter_seven ht' hh).1,
    odd_reduction ht ht' hd he⟩

end D7.Distance
end
