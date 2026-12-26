import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Incidence

/-!
Directed two-factors for the subdivision of an even regular multigraph.
The two local labeling problems are expressed using a successor permutation.
-/
namespace BAM.Core
open Finset
variable {V : Type} [Fintype V]

structure Pattern (π : Equiv.Perm V) where
  f : V → Bool → ℕ
  inj : Function.Injective (fun z : V × Bool => f z.1 z.2)
  range : ∀ v b, 1 ≤ f v b ∧ f v b ≤ 2*Fintype.card V
  arc : Function.Injective (fun v => f v false + f (π v) true)

def Flat (π : Equiv.Perm V) : Prop :=
  ∃ P : Pattern π, ∀ v, P.f v false + P.f v true = 2*Fintype.card V + 1

def Top (π : Equiv.Perm V) : Prop :=
  ∃ P : Pattern π, Function.Injective (fun v => P.f v false + P.f v true) ∧
    (∀ v, Fintype.card V + 2 ≤ P.f v false + P.f v true) ∧
    ∀ v, P.f v false + P.f (π v) true ≤ 3*Fintype.card V

def DoubleRanks (π : Equiv.Perm V) : Prop :=
  ∃ x y : V → ℕ, Function.Injective x ∧ Function.Injective y ∧
    (∀ v, 1 ≤ x v ∧ x v ≤ Fintype.card V ∧ 1 ≤ y v ∧ y v ≤ Fintype.card V) ∧
    Function.Injective (fun v => x v + y v) ∧ Function.Injective (fun v => x v + y (π v))

lemma top_of_double {π : Equiv.Perm V} (h : DoubleRanks π) : Top π := by
  obtain ⟨x, y, hx, hy, hb, hv, he⟩ := h
  let f := fun v b => if b = true then Fintype.card V + y v else x v
  have hi : Function.Injective (fun z : V × Bool => f z.1 z.2) := by
    rintro ⟨v,b⟩ ⟨w,c⟩ heq
    have hbv := hb v
    have hbw := hb w
    cases b <;> cases c <;> simp only [f, Bool.false_eq_true, ite_true, ite_false] at heq
    · rw [hx heq]
    · omega
    · omega
    · rw [hy (Nat.add_left_cancel heq)]
  have hf (v) (b : Bool) : 1 ≤ f v b ∧ f v b ≤ 2*Fintype.card V := by
    have := hb v
    unfold f; split <;> omega
  have ha : Function.Injective (fun v => f v false + f (π v) true) := by
    intro v w h
    simp only [f, Bool.false_eq_true, ite_true, ite_false] at h
    apply he
    dsimp only; omega
  refine ⟨⟨f, hi, hf, ha⟩, ?_, ?_, ?_⟩
  · intro v w h
    simp only [f, Bool.false_eq_true, ite_true, ite_false] at h
    apply hv
    dsimp only; omega
  · intro v
    have := hb v
    simp only [f, Bool.false_eq_true, ite_true, ite_false]
    omega
  · intro v
    have := hb v
    have := hb (π v)
    simp only [f, Bool.false_eq_true, ite_true, ite_false]
    omega

end BAM.Core

namespace BAM.Board
open Finset Core

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t d : ℕ}
    (B : Board X Y E 2 t)

structure Directed (d : ℕ) where
  j : E → Fin d
  b : E → Bool
  ends : Function.Bijective (fun e => (B.L e, b e))
  nodes : Function.Bijective (fun e => (B.R e, j e, b e))
  same : ∀ e e', B.L e = B.L e' → j e = j e'

lemma directed (hd : t = 2*d) : Nonempty (B.Directed d) := by
  obtain ⟨j,b,hj,hb,h⟩ := even_factors B.L B.R d B.left_deg
    (fun v => (B.right_deg v).trans hd)
  exact ⟨⟨j,b,hj,hb,h⟩⟩

namespace Directed
variable {B} (D : B.Directed d)

noncomputable def node : E ≃ Y × Fin d × Bool := Equiv.ofBijective _ D.nodes

noncomputable def start (j : Fin d) (v : Y) := D.node.symm (v,j,false)

lemma start_spec (j : Fin d) (v : Y) :
    B.R (D.start j v) = v ∧ D.j (D.start j v) = j ∧ D.b (D.start j v) = false := by
  have h : (B.R (D.start j v), D.j (D.start j v), D.b (D.start j v)) = (v, j, false) :=
    D.node.apply_symm_apply _
  exact Prod.mk.inj h |>.imp_right (fun h => Prod.mk.inj h)

lemma opp {e : E} (h : D.b e = false) : D.b (B.mate e) = true := by
  cases h' : D.b (B.mate e) with
  | true => rfl
  | false => exact (B.mate_ne e (D.ends.1 (Prod.ext (B.mateL e) (h'.trans h.symm)))).elim

noncomputable def step (j : Fin d) : Equiv.Perm Y :=
  Equiv.ofBijective (fun v => B.R (B.mate (D.start j v)))
    (Finite.injective_iff_bijective.mp (by
      intro v w h
      have hv := D.start_spec j v
      have hw := D.start_spec j w
      have hm : B.mate (D.start j v) = B.mate (D.start j w) := by
        apply D.nodes.1
        refine Prod.ext h (Prod.ext ?_ ?_)
        · exact (D.same _ _ (B.mateL _)).trans
            ((hv.2.1.trans hw.2.1.symm).trans (D.same _ _ (B.mateL _)).symm)
        · exact (D.opp hv.2.2).trans (D.opp hw.2.2).symm
      exact hv.1.symm.trans ((congrArg B.R (B.mate_bij.1 hm)).trans hw.1)))

lemma step_ne (j : Fin d) (v : Y) : D.step j v ≠ v :=
  fun h => B.mateR _ (h.trans (D.start_spec j v).1.symm)

lemma at_tail {e : E} (h : D.b e = false) :
    D.step (D.j e) (B.R e) = B.R (B.mate e) := by
  have he : D.start (D.j e) (B.R e) = e := by
    apply D.nodes.1
    have hs := D.start_spec (D.j e) (B.R e)
    exact Prod.ext hs.1 (Prod.ext hs.2.1 (hs.2.2.trans h.symm))
  change B.R (B.mate (D.start _ _)) = _
  rw [he]

end Directed
end BAM.Board

namespace BAM.Core
open Finset

variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S T : Finset V}

def Closed (π : Equiv.Perm V) (S : Finset V) := ∀ x ∈ S, π x ∈ S

lemma Closed.back (hs : Closed π S) {x : V} (h : π x ∈ S) : x ∈ S := by
  have hsub : S.image π ⊆ S := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact hs u hu
  have hh : S.image π = S :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ π.injective])
  obtain ⟨u, hu, he⟩ := mem_image.mp (show π x ∈ S.image π from hh.symm ▸ h)
  exact π.injective he ▸ hu

lemma Closed.sdiff (hs : Closed π S) (ht : Closed π T) : Closed π (S \ T) := by
  intro x hx
  obtain ⟨hs', ht'⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hs x hs', mt ht.back ht'⟩

lemma Closed.union (hs : Closed π S) (ht : Closed π T) : Closed π (S ∪ T) := by
  intro x hx
  exact mem_union.mpr ((mem_union.mp hx).imp (hs x) (ht x))

structure Circuit (π : Equiv.Perm V) where
  n : ℕ
  f : ℕ → V
  size : 2 ≤ n
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  step : ∀ i < n, π (f i) = f (if i+1 < n then i+1 else 0)

namespace Circuit
variable (C : Circuit π)

def verts : Finset V := (range C.n).image C.f

lemma mem_iff (v : V) : v ∈ C.verts ↔ ∃ i < C.n, C.f i = v := by
  simp only [verts, mem_image, mem_range]

lemma mem {i : ℕ} (hi : i < C.n) : C.f i ∈ C.verts := (C.mem_iff _).mpr ⟨i,hi,rfl⟩

lemma card : C.verts.card = C.n := by
  unfold verts
  rw [card_image_of_injOn (fun i hi j hj => C.inj _ (mem_range.mp hi) _ (mem_range.mp hj)),
    card_range]

lemma closed : Closed π C.verts := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (C.mem_iff _).mp hx
  rw [C.step i hi]
  exact C.mem (by split <;> omega)

lemma nonempty : C.verts.Nonempty := by
  have := C.size
  exact ⟨_, C.mem (show 0 < C.n by omega)⟩

end Circuit

lemma get_cycle [Fintype V] (π : Equiv.Perm V) (hp : ∀ v, π v ≠ v)
    (S : Finset V) (hs : Closed π S) (hn : S.Nonempty) :
    ∃ C : Circuit π, C.verts ⊆ S := by
  obtain ⟨x,hx⟩ := hn
  let n := Function.minimalPeriod π x
  let f := fun i => π^[i] x
  have h0 : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts x)
  have h1 : n ≠ 1 := fun h => hp x (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  have hi : ∀ i < n, ∀ j < n, f i = f j → i = j :=
    fun _ h _ k => Function.iterate_injOn_Iio_minimalPeriod h k
  have hstep : ∀ i < n, π (f i) = f (if i+1 < n then i+1 else 0) := by
    intro i hi
    unfold f
    rw [← Function.iterate_succ_apply' π i x]
    split
    · rfl
    · rw [show i.succ = n by omega]
      exact Function.iterate_minimalPeriod
  let C : Circuit π := ⟨n, f, by omega, hi, hstep⟩
  have hmem (i) : f i ∈ S := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      unfold f
      rw [Function.iterate_succ_apply']
      exact hs _ ih
  refine ⟨C, ?_⟩
  intro v hv
  obtain ⟨i, -, rfl⟩ := (C.mem_iff _).mp hv
  exact hmem i

end BAM.Core
