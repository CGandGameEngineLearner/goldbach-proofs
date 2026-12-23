import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book015
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book016
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book017
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book019
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Matrix.Mul
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

structure Directory {V : Type} (N : V → Finset V) (m : ℕ) (d : ℕ := 3) where
  host : V ↪ B m
  nav : B m → B d → B m
  index : V → V → B d
  nav_link : ∀ v u, u ∈ N v → nav (host v) (index v u) = host u
  reciprocal : ∀ i j, nav i j ≠ i → ∃! k, nav (nav i j) k = i
  closed : ∀ v j, nav (host v) j ∈ Set.range host
  flags : B m → B d → Bool
  marks : ∀ v u, u ∈ N v ↔ ∃ k, nav (host v) k = host u ∧ flags (host v) k = true

def Directory.numbered {V : Type} (N : V → Finset V) {m d : ℕ}
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (host : V ↪ B m)
    (link : ∀ v, ↥(N v) ↪ B d) : Directory N m d := by
  let index (v u : V) := if h : u ∈ N v then link v ⟨u, h⟩ else 0
  let edge i j u := ∃ v, host v = i ∧ u ∈ N v ∧ index v u = j
  let nav i j := if h : ∃ u, edge i j u then host h.choose else i
  have found {i j} (h : ∃ u, edge i j u) : ∃ u, edge i j u ∧ nav i j = host u :=
    ⟨h.choose, h.choose_spec, dite_eq_left h⟩
  have moving {i j} (h : nav i j ≠ i) : ∃ u, edge i j u ∧ nav i j = host u :=
    found (by by_contra hn; exact h (dite_eq_right hn))
  have follow v u (h : u ∈ N v) : nav (host v) (index v u) = host u := by
    obtain ⟨w, ⟨v', hv, hw, he⟩, hn⟩ := found (i := host v) (j := index v u) ⟨u, v, rfl, h, rfl⟩
    have := host.injective hv
    subst v'
    simp only [index, dite_eq_left hw, dite_eq_left h] at he
    have : w = u := congrArg Subtype.val ((link v).injective he)
    rwa [this] at hn
  refine ⟨host, nav, index, follow, ?_, ?_, fun i j => decide (∃ u, edge i j u), ?_⟩
  · intro i j h
    obtain ⟨u, ⟨v, hv, hu, _⟩, hn⟩ := moving h
    refine ⟨index u v, by rw [hn]; exact (follow _ _ (hs _ _ hu)).trans hv, ?_⟩
    intro k hk
    obtain ⟨w, ⟨z, hz, _, he⟩, hw⟩ := moving (show nav (nav i j) k ≠ nav i j by rw [hk]; exact h.symm)
    rw [host.injective (hz.trans hn), host.injective (hw.symm.trans (hk.trans hv.symm))] at he
    exact he.symm
  · intro v j
    by_cases h : nav (host v) j = host v
    · exact ⟨v, h.symm⟩
    obtain ⟨u, _, hu⟩ := moving h
    exact ⟨u, hu.symm⟩
  · intro v u
    constructor
    · intro h
      exact ⟨index v u, follow _ _ h, decide_eq_true ⟨u, v, rfl, h, rfl⟩⟩
    · rintro ⟨j, hn, hf⟩
      obtain ⟨w, ⟨z, hz, hw, _⟩, he⟩ := found (of_decide_eq_true hf)
      rwa [host.injective hz, host.injective (he.symm.trans hn)] at hw

theorem Directory.numbered_moving {V : Type} (N : V → Finset V) {m d : ℕ}
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (host : V ↪ B m) (link : ∀ v, ↥(N v) ↪ B d) :
    let A := Directory.numbered N hs host link
    ∀ i j, A.nav i j ≠ i → A.flags i j = true := by
  intro A i j h
  dsimp only [A, Directory.numbered] at h ⊢
  apply decide_eq_true
  exact Classical.byContradiction (fun hn => h (dite_eq_right hn))

theorem directory {V : Type} [Fintype V] (N : V → Finset V) (m : ℕ)
    (hs : ∀ v u, u ∈ N v → v ∈ N u) (hd : ∀ v, (N v).card ≤ 8)
    (hm : Fintype.card V ≤ 2 ^ m) : Nonempty (Directory N m) := by
  obtain ⟨host⟩ : Nonempty (V ↪ B m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let link (v : V) : ↥(N v) ↪ B 3 :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hd v))
  exact ⟨Directory.numbered N hs host link⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

variable {I : Type} [Fintype I]

abbrev Fmt.pi (A : I → Format) : Format :=
  ⟨∀ i, (A i).obj, Σ i, (A i).pins,
    (Equiv.piCongrRight (fun i => (A i).code)).trans
      (Equiv.piCurry (fun i (_ : (A i).pins) => Bool)).symm⟩

@[simp] theorem Fmt.width_pi (A : I → Format) :
    (Fmt.pi A).width = ∑ i, (A i).width := Fintype.card_sigma

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem Kernel.renamePins {A B C D : Format} {f : A.obj → B.obj → F}
    {g : C.obj → D.obj → F} {n : ℕ} (h : Kernel F u L A B f n)
    (e : A.pins ≃ C.pins) (d : B.pins ≃ D.pins)
    (hg : ∀ x y, f (A.code.symm (x ∘ e)) (B.code.symm (y ∘ d)) =
      g (C.code.symm x) (D.code.symm y)) : Kernel F u L C D g n := by
  intro a b i j
  have k := h a b (e.trans i) (d.trans j)
  simp only [view_apply, Equiv.coe_trans, ← Function.comp_assoc, hg] at k
  exact k

private def optionPins (A : Option I → Format) :
    (A none).pins ⊕ (Σ i, (A (some i)).pins) ≃ Σ i, (A i).pins where
  toFun
    | .inl x => ⟨none, x⟩
    | .inr ⟨i, x⟩ => ⟨some i, x⟩
  invFun
    | ⟨none, x⟩ => .inl x
    | ⟨some i, x⟩ => .inr ⟨i, x⟩
  left_inv := by rintro (x | ⟨i, x⟩) <;> rfl
  right_inv := by rintro ⟨_ | i, x⟩ <;> rfl

theorem Kernel.family {A B : I → Format} {f : (i : I) → (A i).obj → (B i).obj → F}
    {m : I → ℕ} (h : ∀ i, Kernel F u L (A i) (B i) (f i) (m i)) :
    Kernel F u L (Fmt.pi A) (Fmt.pi B) (fun x y => ∏ i, f i (x i) (y i)) (∑ i, m i) := by
  refine Fintype.induction_empty_option (P := fun I => ∀ (A B : I → Format)
    (f : (i : I) → (A i).obj → (B i).obj → F) (m : I → ℕ),
    (∀ i, Kernel F u L (A i) (B i) (f i) (m i)) →
      Kernel F u L (Fmt.pi A) (Fmt.pi B) (fun x y => ∏ i, f i (x i) (y i)) (∑ i, m i))
    ?_ ?_ ?_ I A B f m h
  · intro J I _ e ih A B f m h
    let _ := Fintype.ofEquiv I e.symm
    have k := ih (fun j => A (e j)) (fun j => B (e j)) (fun j => f (e j))
      (fun j => m (e j)) (fun j => h (e j))
    rw [e.sum_comp] at k
    refine k.renamePins (e.sigmaCongrLeft (β := fun i => (A i).pins))
      (e.sigmaCongrLeft (β := fun i => (B i).pins)) ?_
    intro x y
    exact e.prod_comp (fun i => f i ((Fmt.pi A).code.symm x i) ((Fmt.pi B).code.symm y i))
  · intro A B f m h
    let emp (C : PEmpty → Format) : (Fmt.pi C).pins ≃ slots .unit :=
      ⟨fun x => x.1.elim, Empty.elim, fun x => x.1.elim, fun x => Empty.elim x⟩
    refine Kernel.of_layout (emp A) (emp B) ⟨0, Nat.zero_le _, ?_⟩
    simpa using (Wide.empty (K := F) (u := u) (labels := L))
  · intro J _ ih A B f m h
    have k := ih (fun j => A (some j)) (fun j => B (some j)) (fun j => f (some j))
      (fun j => m (some j)) (fun j => h (some j))
    rw [Fintype.sum_option]
    refine ((h none).par k).renamePins (optionPins A) (optionPins B) ?_
    intro x y
    rw [Fintype.prod_option]
    rfl

theorem Map.family {A B : I → Format} {f : (i : I) → (A i).obj → (B i).obj}
    {m : I → ℕ} (h : ∀ i, Map F u L (A i) (B i) (f i) (m i)) :
    Map F u L (Fmt.pi A) (Fmt.pi B) (fun x i => f i (x i)) (∑ i, m i) := by
  unfold Map at h ⊢
  convert Kernel.family h using 1
  funext x y
  by_cases he : (fun i => f i (x i)) = y
  · subst y
    simp
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical
variable {F : Type} [Field F] {A B C D : Format} {u m n : ℕ} {L : Set (Table F)}

def Action (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj) (w : A.obj → F) (m : ℕ) : Prop :=
  Kernel F u L A B (fun x y => if f x = y then w x else 0) m

def lookup (F : Type) (A B : Format) (f : A.obj → B.obj → F) : Table F :=
  ⟨word A.width, word B.width, fun x y => f (view A (names A) x) (view B (names B) y)⟩

theorem Kernel.lookup {f : A.obj → B.obj → F} (hu : A.width + B.width ≤ u)
    (hl : Assembly.lookup F A B f ∈ L) : Kernel F u L A B f (1 + A.width + B.width) := by
  apply Kernel.of_layout (names A) (names B)
  exact ⟨_, by simp [add_assoc], .table _ _ _ (by simpa using hu) (.inr hl)⟩

theorem Kernel.vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj → F)
    (h : ∀ i, Kernel F u L A B (f i) m) :
    Kernel F u L (.vec t A) (.vec t B) (fun x y => ∏ i, f i (x i) (y i)) (2 ^ t * m) := by
  have hs := Kernel.family (A := fun _ => A) (B := fun _ => B) h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hs
  exact hs.renamePins (Equiv.sigmaEquivProd _ _) (Equiv.sigmaEquivProd _ _) fun _ _ => rfl

namespace Action
variable {f : A.obj → B.obj} {w : A.obj → F}

theorem mono (h : Action F u L A B f w m) (hm : m ≤ n) : Action F u L A B f w n :=
  Kernel.mono h hm

theorem of_map (h : Map F u L A B f m) : Action F u L A B f (fun _ => 1) m := h

theorem comp {g : B.obj → C.obj} {v : B.obj → F}
    (h : Action F u L A B f w m) (k : Action F u L B C g v n) :
    Action F u L A C (g ∘ f) (fun x => w x * v (f x)) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  have hh := Kernel.comp h k
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
  simpa only [Action, Function.comp_apply, mul_ite, mul_zero] using hh

theorem par {g : C.obj → D.obj} {v : C.obj → F} (h : Action F u L A B f w m)
    (k : Action F u L C D g v n) :
    Action F u L (.pair A C) (.pair B D) (Prod.map f g) (fun x => w x.1 * v x.2) (m + n) := by
  have hh := Kernel.par h k
  simp only [ite_mul, zero_mul] at hh
  simpa only [Action, Prod.ext_iff, Prod.map_fst, Prod.map_snd, ite_and, mul_ite, mul_zero] using hh

theorem pre {g : C.obj → A.obj} (h : Action F u L A B f w m) (k : Map F u L C A g n) :
    Action F u L C B (f ∘ g) (w ∘ g) (n + m) := k.then_kernel h

theorem post {g : B.obj → C.obj} (h : Action F u L A B f w m) (k : Map F u L B C g n) :
    Action F u L A C (g ∘ f) w (m + n) := by
  simpa only [mul_one] using h.comp (of_map k)

theorem vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj) (w : Coloring.B t → A.obj → F)
    (h : ∀ i, Action F u L A B (f i) (w i) m) :
    Action F u L (.vec t A) (.vec t B) (fun x i => f i (x i)) (fun x => ∏ i, w i (x i)) (2 ^ t * m) := by
  have hk := Kernel.vec _ h
  unfold Action
  convert hk using 1
  funext x y
  by_cases he : (fun i => f i (x i)) = y
  · subst y
    simp
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end Action

theorem Map.vec {t : ℕ} (f : Coloring.B t → A.obj → B.obj) (h : ∀ i, Map F u L A B (f i) m) :
    Map F u L (.vec t A) (.vec t B) (fun x i => f i (x i)) (2 ^ t * m) := by
  have he := Action.vec f _ (fun i => Action.of_map (h i))
  simp only [Finset.prod_const_one] at he
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m n : ℕ} {L : Set (Table F)} {I J : Type*}
  {A B C D : Format}

def Computes (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (x : I → A.obj) (y : I → B.obj) (w : I → F) (m : ℕ) : Prop :=
  ∃ f, Kernel F u L A B f m ∧ ∀ i v, f (x i) v = if y i = v then w i else 0

namespace Computes

variable {x : I → A.obj} {y : I → B.obj} {z : I → C.obj}
  {w v : I → F}

theorem restrict (h : Computes F u L A B x y w m) (j : J → I) :
    Computes F u L A B (x ∘ j) (y ∘ j) (w ∘ j) m :=
  let ⟨f, k, he⟩ := h
  ⟨f, k, fun i => he (j i)⟩

theorem mono (h : Computes F u L A B x y w m) (hm : m ≤ n) :
    Computes F u L A B x y w n :=
  let ⟨f, k, he⟩ := h
  ⟨f, k.mono hm, he⟩

theorem comp (h : Computes F u L A B x y w m) (k : Computes F u L B C y z v n) :
    Computes F u L A C x z (fun i => w i * v i) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨_, hf.comp hg, fun i t => ?_⟩
  simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    hg', mul_ite, mul_zero]

theorem par {q : I → D.obj} (h : Computes F u L A B x y w m) (k : Computes F u L C D z q v n) :
    Computes F u L (.pair A C) (.pair B D) (fun i => (x i, z i)) (fun i => (y i, q i))
      (fun i => w i * v i) (m + n) := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨_, hf.par hg, fun i t => ?_⟩
  simp only [he, hg', ite_mul, zero_mul]
  simp only [Prod.ext_iff, ite_and, mul_ite, mul_zero]

theorem of_action {f : A.obj → B.obj} {p : A.obj → F} (h : Action F u L A B f p m)
    (hf : ∀ i, f (x i) = y i) (hp : ∀ i, p (x i) = w i) : Computes F u L A B x y w m :=
  ⟨_, h, fun i t => by simp only [hf, hp]⟩

theorem of_map {f : A.obj → B.obj} (h : Map F u L A B f m)
    (hf : ∀ i, f (x i) = y i) : Computes F u L A B x y (fun _ => 1) m :=
  of_action (Action.of_map h) hf (fun _ => rfl)

theorem pair (hu : 3 ≤ u) (h : Computes F u L A B x y w m) (k : Computes F u L A C x z v n) :
    Computes F u L A (.pair B C) x (fun i => (y i, z i)) (fun i => w i * v i)
      (20 * A.width + (m + n)) := by
  have c : Circuit F A (.pair A A) (fun a => (a, a)) (5 * A.width) := by
    refine (Circuit.project (D := .pair A A) (Sum.elim id id) ?_).mono ?_
    · rintro a (i|i) <;> rfl
    · simp only [Format.width_pair]; omega
  have cp := of_map (L := L) (x := x) (Map.circuit hu c) (fun _ => rfl)
  have hh := cp.comp (h.par k)
  simpa only [one_mul, ← mul_assoc, show 4 * 5 = 20 by decide] using hh

end Computes
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Install
open scoped Classical

variable {F : Type} [Field F] {j v m : ℕ}

theorem labeled_perm {A D : Type} (name : B j ≃ A) (a : B j → A)
    (x y : B j → D) :
    (List.ofFn (fun i => (a i, y i))).Perm (List.ofFn (fun i => (name i, x i))) ↔
      Function.Bijective a ∧ ∀ i, y i = x (name.symm (a i)) := by
  constructor
  · intro h
    have he := h.map Prod.fst
    simp only [List.map_ofFn, Function.comp_def] at he
    have hi := List.nodup_ofFn.mp (he.symm.nodup (List.nodup_ofFn.mpr name.injective))
    have hh : Function.Surjective a := by
      intro k
      exact List.mem_ofFn.mp (he.symm.subset (List.mem_ofFn.mpr ⟨name.symm k, name.apply_symm_apply _⟩))
    refine ⟨⟨hi, hh⟩, fun i => ?_⟩
    obtain ⟨l, hl⟩ := List.mem_ofFn.mp (h.subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [← (Prod.mk.inj hl).1, name.symm_apply_apply]
    exact (Prod.mk.inj hl).2.symm
  · rintro ⟨ha, h⟩
    let e := (Equiv.ofBijective a ha).trans name.symm
    have he : (fun i => (a i, y i)) = (fun i => (name i, x i)) ∘ e := by
      funext i
      exact Prod.ext (name.apply_symm_apply _).symm (h i)
    rw [he]
    exact Equiv.Perm.ofFn_comp_perm _ _

abbrev PermBus (j v : ℕ) :=
  (B j × slots (word v)) ⊕ (B j × (slots (word j) ⊕ slots (word v)))

def PermBus.address (z : PermBus j v → Bool) (i : B j) :=
  Control.decode j (fun p => z (.inr (i, .inl p)))

def PermBus.valid (z : PermBus j v → Bool) : Prop :=
  Function.Bijective (address z) ∧ ∀ i p, z (.inr (i, .inr p)) = z (.inl (address z i, p))

theorem permutation_weight (ht : Radix.Tag F j v m) :
    Weight F (fun z : PermBus j v → Bool => if PermBus.valid z then 1 else 0) m := by
  obtain ⟨A, hA⟩ := Layout.exists_tree (word j) j
  obtain ⟨B, hB⟩ := Layout.exists_tree (word v) j
  obtain ⟨C, hC⟩ := Layout.exists_tree (Tagged.row j (word v)) j
  let a := A.read (Tagged.indices j)
  have hi : Function.Injective a := List.nodup_ofFn.mp (by rw [hA]; exact Tagged.indices_nodup _)
  let π := Equiv.ofBijective (Control.index j ∘ a)
    (Finite.injective_iff_bijective.mp ((Control.index j).injective.comp hi))
  let e := ((π.symm.prodCongr (.refl _)).trans B.positions).sumCongr C.positions
  apply Weight.of_layout (a := Tagged.inputs j (word v)) e
  refine ⟨m, le_rfl, ?_⟩
  unfold Radix.Tag at ht
  convert ht using 1
  funext ⟨x, y⟩ _
  let z := bits (Tagged.inputs j (word v)) (x, y) ∘ e
  let n := π.trans (Control.index j).symm
  let s := fun i => (C.read y i).1
  let t := fun i => (C.read y i).2
  have hn : ⇑n = a := by funext i; exact (Control.index j).symm_apply_apply _
  have hL : flatten j (Tagged.label j x) = List.ofFn (fun i => (n i, B.read x i)) := by
    rw [Tagged.label, Control.flatten_zip, ← hB, ← hA, Control.zip_ofFn, hn]
  have hR : flatten j y = List.ofFn (fun i => (s i, t i)) := (hC y).symm
  have he (i : Coloring.B j) : PermBus.address z i = Control.index j (s i) := rfl
  have hb : Function.Bijective (PermBus.address z) ↔ Function.Bijective s := by
    constructor
    · intro h
      have h' := (Control.index j).symm.bijective.comp h
      simpa only [Function.comp_def, he, Equiv.symm_apply_apply] using h'
    · exact fun h => (Control.index j).bijective.comp h
  have hy (i : Coloring.B j) : (∀ p, z (.inr (i, .inr p)) = z (.inl (PermBus.address z i, p))) ↔
      t i = B.read x (n.symm (s i)) := by
    change _ ↔ (bits (word v)).symm _ = (bits (word v)).symm _
    rw [(bits (word v)).symm.injective.eq_iff, funext_iff]
    rfl
  have hv : PermBus.valid z ↔ (flatten j y).Perm (flatten j (Tagged.label j x)) := by
    rw [hL, hR, labeled_perm, PermBus.valid, hb]
    simp only [hy]
  change (if PermBus.valid z then (1 : F) else 0) = Tagged.tag F j (word v) (x, y) ()
  simp only [Tagged.tag, Tagged.permuted, hv]

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Install
open scoped Classical

variable {F : Type} [Field F] {j v m u : ℕ} {L : Set (Table F)} (A : Format)

abbrev exchangeIn (j : ℕ) := (Perm j).pair (.vec j A)
abbrev exchangeOut (j : ℕ) := Format.vec j A

def exchange (F : Type) [Field F] (x : (exchangeIn A j).obj) (y : (exchangeOut A j).obj) : F :=
  if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then 1 else 0

def exchangeCheck (F : Type) [Field F] (z : (exchangeIn A j).pins ⊕ (exchangeOut A j).pins → Bool) :=
  exchange A F ((exchangeIn A j).code.symm (z ∘ Sum.inl)) ((exchangeOut A j).code.symm (z ∘ Sum.inr))

private def namesIn (e : A.pins ↪ slots (word v)) :
    (exchangeIn A j).pins ⊕ (exchangeOut A j).pins ↪ PermBus j v :=
  ((Equiv.sumComm _ _).sumCongr (.refl _)).toEmbedding.trans
    ((Equiv.sumAssoc _ _ _).toEmbedding.trans
      (((Function.Embedding.refl _).prodMap e).sumMap
        ((Equiv.prodSumDistrib _ _ _).symm.toEmbedding.trans
          ((Function.Embedding.refl _).prodMap ((Function.Embedding.refl _).sumMap e)))))

private theorem pad_weight {I T : Type} [Fintype I] [Fintype T] (e : I ↪ T)
    {f : (T → Bool) → F} (h : Weight F f m) :
    Weight F (fun x => f (Function.extend e x (fun _ => false)))
      (Fintype.card I + 34 * Fintype.card T + m) := by
  have hd : Depends (fun x => Function.extend e x (fun _ => false)) 1 := by
    intro k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hk
      exact ⟨{a}, by simp, fun x y h => by simpa [e.injective.extend_apply] using h a (by simp)⟩
    · exact ⟨∅, by simp, fun x y _ => by simp only [Function.extend_apply' _ _ _ hk]⟩
  exact (hd.bnet F).weight h

theorem exchange_weight (ht : Radix.Tag F j v m) (ha : A.width ≤ v) :
    Weight F (exchangeCheck (j := j) A F) (m + 100 * 2 ^ j * (j + v + 1)) := by
  obtain ⟨e⟩ : Nonempty (A.pins ↪ slots (word v)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Format.width] using ha)
  let k := namesIn (j := j) A e
  have h := pad_weight k (permutation_weight ht)
  have hn : Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) +
      34 * Fintype.card (PermBus j v) + m ≤ m + 100 * 2 ^ j * (j + v + 1) := by
    have hh := Fintype.card_le_of_embedding k
    change Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) ≤ Fintype.card (PermBus j v) at hh
    have he : Fintype.card (PermBus j v) = 2 ^ j * v + 2 ^ j * (j + v) := by simp [PermBus]
    rw [he] at hh ⊢
    generalize Fintype.card ((exchangeIn A j).pins ⊕ (exchangeOut A j).pins) = n at hh ⊢
    ring_nf at hh ⊢
    omega
  convert h.mono hn using 1
  funext z
  let t := Function.extend k z (fun _ => false)
  let x := (exchangeIn A j).code.symm (z ∘ Sum.inl)
  let y := (exchangeOut A j).code.symm (z ∘ Sum.inr)
  have h₁ (i : B j) (s : A.pins) : t (.inl (i, e s)) = z (.inl (.inr (i, s))) :=
    k.injective.extend_apply _ _ (.inl (.inr (i, s)))
  have h₂ (i : B j) (s : A.pins) : t (.inr (i, .inr (e s))) = z (.inr (i, s)) :=
    k.injective.extend_apply _ _ (.inr (i, s))
  have haddr : PermBus.address t = x.1 := by
    funext i
    apply congrArg (Control.decode j)
    funext s
    exact k.injective.extend_apply _ _ (.inl (.inl (i, s)))
  have hp (i l : B j) :
      y i = x.2 l ↔ ∀ s, t (.inr (i, .inr s)) = t (.inl (l, s)) := by
    change A.code.symm _ = A.code.symm _ ↔ _
    rw [A.code.symm.injective.eq_iff, funext_iff]
    constructor
    · intro he s
      by_cases hs : s ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hs
        rw [h₁, h₂]
        exact he _
      have he₁ : Sum.inr (i, Sum.inr s) ∉ Set.range k := by
        rintro ⟨(a | a) | a, hh⟩ <;> first
          | solve | cases hh
          | exact hs ⟨a.2, Sum.inr.inj (Prod.mk.inj (Sum.inr.inj hh)).2⟩
      have he₂ : Sum.inl (l, s) ∉ Set.range k := by
        rintro ⟨(a | a) | a, hh⟩ <;> first
          | solve | cases hh
          | exact hs ⟨a.2, (Prod.mk.inj (Sum.inl.inj hh)).2⟩
      simp only [t, Function.extend_apply' _ _ _ he₁, Function.extend_apply' _ _ _ he₂]
    · intro h s
      exact (h₂ i s).symm.trans ((h (e s)).trans (h₁ l s))
  have he : PermBus.valid t ↔ Function.Bijective x.1 ∧ y = x.2 ∘ x.1 := by
    simp only [PermBus.valid, haddr, funext_iff, Function.comp_apply, hp]
  change (if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then (1 : F) else 0) =
    if PermBus.valid t then 1 else 0
  simp only [he]

theorem permutation_kernel (hu : 3 ≤ u) (ht : Radix.Tag F j v m) (ha : A.width ≤ v) :
    Kernel F u L (exchangeIn A j) (exchangeOut A j) (exchange A F)
      (4 * m + 1000 * 2 ^ j * (j + v + 1)) := by
  have h := Kernel.of_weight hu (Transcript.of_weight (L := L) hu (exchange_weight A ht ha))
  have hh : 4 * (m + 100 * 2 ^ j * (j + v + 1)) + 4 * (exchangeOut A j).width ≤ 4 * m + 1000 * 2 ^ j * (j + v + 1) := by
    rw [Format.width_vec]
    have := Nat.mul_le_mul_left (2 ^ j) ha
    ring_nf at this ⊢
    omega
  simpa [exchangeCheck, Function.comp_def] using h.mono hh

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

def Access (F : Type) [Field F] (u : ℕ) (L : Set (Table F)) (j v n : ℕ) : Prop :=
  ∀ A : Format, A.width ≤ v →
    Kernel F u L (exchangeIn A j) (exchangeOut A j) (exchange A F) (4 * n + 1000 * 2 ^ j * (j + v + 1))

variable {F : Type} [Field F] {u j v n : ℕ} {L : Set (Table F)}

theorem Access.tag (h : 3 ≤ u) (ht : Radix.Tag F j v n) : Access F u L j v n :=
  fun A => permutation_kernel A h ht

theorem Access.widen {u' : ℕ} {L' : Set (Table F)} (h : Access F u L j v n)
    (hu : u ≤ u') (hL : L ⊆ L') : Access F u' L' j v n :=
  fun A ha => (h A ha).widen hu hL

end OAI.LinearAlgebra.MatrixExponent.Assembly
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Install
open Finset

theorem exists_bins {α β : Type} [Fintype α] [DecidableEq β] (group : α → β) (u v : ℕ)
    (hs : ∀ y, (Finset.univ.filter (fun x => group x = y)).card ≤ u)
    (hu : 0 < u) (hc : Fintype.card α ≤ v * u) :
    ∃ e : α ↪ Fin v × Fin (2 * u), ∀ x y, group x = group y → (e x).1 = (e y).1 := by
  classical
  by_cases hv : v = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa [hv] using hc)
    exact ⟨⟨isEmptyElim, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩
  let _ : NeZero v := ⟨hv⟩
  let bin (p : β → Fin v) (s : Finset β) (j : Fin v) :=
    univ.filter (fun x => group x ∈ s ∧ p (group x) = j)
  have assign (s : Finset β) : ∃ p, ∀ j, (bin p s j).card ≤ 2 * u := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp [bin]⟩
    | insert y s hy ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨i, hi⟩ := Fintype.exists_card_fiber_le_of_card_le_mul (f := p ∘ group)
        (n := u) (by simpa using hc)
      let q := Function.update p y i
      refine ⟨q, fun j => ?_⟩
      by_cases he : i = j
      · subst j
        have sub : bin q (insert y s) i ⊆
            univ.filter (fun x => (p ∘ group) x = i) ∪ univ.filter (fun x => group x = y) := by
          intro x hx
          by_cases h : group x = y
          · simp [h]
          · have := (mem_filter.mp hx).2.2
            simp [q, h] at this
            simp [this]
        exact (card_le_card sub).trans ((card_union_le _ _).trans (by simpa [two_mul] using Nat.add_le_add hi (hs y)))
      · apply (card_le_card ?_).trans (hp j)
        intro x hx
        by_cases h : group x = y
        · simp [bin, q, h, he] at hx
        · simpa [bin, q, h] using hx
  let s := univ.image group
  obtain ⟨p, hp⟩ := assign s
  have index (j : Fin v) : ∃ f : α → Fin (2 * u), Set.InjOn f (bin p s j) := by
    obtain ⟨e⟩ : Nonempty (bin p s j ↪ Fin (2 * u)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hp j)
    refine ⟨fun x => if h : x ∈ bin p s j then e ⟨x, h⟩ else ⟨0, by omega⟩, ?_⟩
    intro x hx y hy he
    simp only [mem_coe] at hx hy
    simp only [dite_eq_left hx, dite_eq_left hy] at he
    exact congrArg Subtype.val (e.injective he)
  choose f hf using index
  have mem (x : α) : x ∈ bin p s (p (group x)) := by simp [bin, s]
  let pack (x : α) := (p (group x), f (p (group x)) x)
  have inj : Function.Injective pack := by
    intro x y e
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    rw [h₁] at h₂
    exact hf _ (h₁ ▸ mem x) (mem y) h₂
  exact ⟨⟨pack, inj⟩, fun _ _ h => congrArg p h⟩

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

theorem push {F I J : Type} [Field F] [Fintype J] {a b : Wire}
    {f : Val a → Val b → F} {m n : ℕ} (hf : Net F a b f m) (i : I ≃ slots b)
    {g : (I → Bool) → (J → Bool)} (hg : BNet F g n)
    (valid : (J → Bool) → Prop) (orig : (I → Bool) → F) (result : (J → Bool) → F)
    (h : ∀ x y, f x y ≠ 0 → let z := bits b y ∘ i
      valid (g z) ∧ result (g z) = orig z) :
    ∃ v ≤ m + n, ∃ (c : Wire) (j : J ≃ slots c) (k : Val a → Val c → F),
      Net F a c k v ∧ (∀ x y, k x y ≠ 0 → valid (bits c y ∘ j)) ∧
      ∀ x, (∑ y, f x y * orig (bits b y ∘ i)) = ∑ y, k x y * result (bits c y ∘ j) := by
  let c := word (Fintype.card J)
  let _ : DecidableEq (Val c) := valDecidableEq c
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  let emit (y : Val b) := (bits c).symm (g (bits b y ∘ i) ∘ j.symm)
  have eqn (y) : bits c (emit y) ∘ j = g (bits b y ∘ i) := by
    simp [emit, Function.comp_def]
  obtain ⟨u, hu, emit_net⟩ := hg b c i j
  refine ⟨m + u, Nat.add_le_add_left hu m, c, j, _, hf.comp emit_net, ?_, ?_⟩
  · intro x z hz
    by_contra hn
    apply hz
    apply Finset.sum_eq_zero
    intro y _
    change f x y * (@ite F (emit y = z) (valDecidableEq c _ _) 1 0) = 0
    by_cases hy : f x y = 0
    · simp [hy]
    · have ne : emit y ≠ z := by
        rintro rfl
        exact hn (by rw [eqn]; exact (h x y hy).1)
      simp [ne]
  · intro x
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    change _ = f x y * result (bits c (emit y) ∘ j)
    by_cases hy : f x y = 0
    · simp [hy]
    · rw [eqn, (h x y hy).2]

end OAI.LinearAlgebra.MatrixExponent.Install
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Install.Weight
open Classical

variable {F I J : Type} [Field F] [Fintype I] [Fintype J]

private theorem free (a : Wire) : Net F .unit a (fun _ _ => 1) (wd a) := by
  induction a with
  | unit => exact Net.empty
  | bit => exact Net.table _ _ _ (by decide)
  | pair a b ha hb =>
    simpa only [one_mul, wd] using (ha.par hb).pre (.unit' _)

private theorem sum_aux (b : Wire) (j : J ≃ slots b) {f : (I ⊕ J → Bool) → F} {m : ℕ} (h : Weight F f m) :
    Weight F (fun x => ∑ y : J → Bool, f (Sum.elim x y)) (Fintype.card I + Fintype.card J + m) := by
  intro a i
  obtain ⟨n, hn, k⟩ := h (.pair a b) (i.sumCongr j)
  obtain ⟨u, hu, id⟩ := DNet.id F a
  have G := ((id.par (free b)).pre (.unit' _)).comp k
  refine ⟨u + wd b + n, ?_, ?_⟩
  · simpa [Fintype.card_congr i, Fintype.card_congr j] using Nat.add_le_add (Nat.add_le_add_right hu (wd b)) hn
  have he (x : Val a) (y : Val b) : bits (.pair a b) (x, y) ∘ (i.sumCongr j) =
      Sum.elim (bits a x ∘ i) (bits b y ∘ j) := by funext z; cases z <;> rfl
  convert G using 1
  funext x _
  change (∑ y : J → Bool, f (Sum.elim (bits a x ∘ i) y)) = ∑ p : Val a × Val b,
    ((if x = p.1 then 1 else 0) * 1) * f (bits (.pair a b) p ∘ (i.sumCongr j))
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
  let e := (bits b).trans (j.symm.arrowCongr (Equiv.refl Bool))
  exact (e.sum_comp (fun y => f (Sum.elim (bits a x ∘ i) y))).symm

theorem sum_out {f : (I ⊕ J → Bool) → F} {m : ℕ} (h : Weight F f m) :
    Weight F (fun x => ∑ y : J → Bool, f (Sum.elim x y)) (Fintype.card I + Fintype.card J + m) :=
  sum_aux (word (Fintype.card J)) (Fintype.equivOfCardEq (by simp)) h

end OAI.LinearAlgebra.MatrixExponent.Install.Weight
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install.BNet

theorem finite_share {F I J C : Type} [Field F] [Fintype I] [Fintype J] [Fintype C]
    {m : ℕ} (f : C → (I → Bool) → J → Bool) (h : ∀ c, BNet F (f c) m) :
    BNet F (fun x (p : C × J) => f p.1 x p.2)
      (Fintype.card I + Fintype.card C * (5 * Fintype.card I + m)) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun T => ∀ f : T → (I → Bool) → J → Bool, (∀ c, BNet F (f c) m) →
      BNet F (fun x (p : T × J) => f p.1 x p.2)
        (Fintype.card I + Fintype.card T * (5 * Fintype.card I + m)))
    ?_ ?_ ?_ C f h
  · intro A B _ e ih g hg
    let := Fintype.ofEquiv B e.symm
    have h' := (ih (g ∘ e) (fun c => hg (e c))).rename (.refl I) (e.prodCongr (.refl J))
    rw [Fintype.card_congr e] at h'
    convert h' using 1
    funext x ⟨b, j⟩
    simp
  · intro g _
    have h' : Depends (fun x (p : PEmpty × J) => g p.1 x p.2) 0 := fun p => p.1.elim
    simpa using h'.bnet F
  · intro A _ ih g hg
    have h' := (hg none).pair (ih (fun a => g (some a)) (fun a => hg (some a)))
    convert h'.rename (.refl I) optionProdEquiv.symm using 1
    · funext x ⟨a, j⟩
      cases a <;> rfl
    · rw [Fintype.card_option]
      ring

end OAI.LinearAlgebra.MatrixExponent.Install.BNet
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {I J : Type}

private def masked (x : Bus I J ⊕ I → Bool) : Records I J :=
  Sum.elim (fun i => x (.inl (.inl i)) && x (.inr i)) (fun z => x (.inl (.inr z)))

private theorem masked_local : Depends (masked (I := I) (J := J)) 2 := by
  classical
  rintro (i | z)
  · refine ⟨{.inl (.inl i), .inr i}, by simp, fun x y he => ?_⟩
    exact congrArg₂ Bool.and (he _ (by simp)) (he _ (by simp))
  · exact ⟨{.inl (.inr z)}, by simp, fun _ _ he => he _ (by simp)⟩

variable (F : Type) [Field F] {w r : ℕ} (ids : slots (word w) → Fin r)

private abbrev Port (w r : ℕ) := Bus (Idx w) (Fin r)

private def oneBatch (q j : ℕ) (x : Port w r → Bool) : Unit ⊕ Port w r → Bool :=
  Sum.elim (fun _ => decide (∃ i, bucket q j (x ∘ Sum.inl) i = true))
    (select (fun v => Control.decode w (v ∘ ids)) q j x)

private theorem oneBatch_net (q j : ℕ) :
    BNet F (oneBatch ids q j) (100000 * 2 ^ w * ((1 + w) ^ 4 + r)) := by
  have hb := Control.bucket_bnet F w q j
  have test := (hb.pull (Sum.inl : Idx w → Port w r)).comp (BNet.any F (Idx w))
  have both := hb.parallel (BNet.id F (Idx w × Fin r))
  have get := (Control.read_net F w).pull (Sum.map id (Prod.map id ids))
  have mask := (BNet.id F (Port w r)).pair (both.comp get)
  have mark := (masked_local (I := Idx w) (J := Fin r)).bnet F
  have all := test.pair (mask.comp mark)
  convert all.mono (n := 100000 * 2 ^ w * ((1 + w) ^ 4 + r)) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word, localCost]
    have hp := Nat.one_le_pow w 2 (by decide)
    ring_nf
    omega) using 1
  funext x z
  cases z with
  | inl b =>
    rw [Bool.eq_iff_iff]
    simp only [oneBatch, Sum.elim_inl, Function.comp_apply, decide_eq_true_eq]
    rfl
  | inr z => cases z <;> rfl

private theorem batches_net (q t : ℕ) :
    BNet F (batches (fun v => Control.decode w (v ∘ ids)) q t)
      (10000000 * 2 ^ t * 2 ^ w * ((1 + w) ^ 4 + r)) := by
  have k := BNet.share t (fun j => oneBatch ids q j.val) (fun j => oneBatch_net F ids q j.val)
  let layout : Idx t × (Unit ⊕ Port w r) ≃ Bus (Idx t) (Port w r) :=
    (Equiv.prodSumDistrib _ _ _).trans ((Equiv.prodUnique _ Unit).sumCongr (.refl _))
  have h := k.rename (.refl _) layout
  convert h.mono (n := 10000000 * 2 ^ t * 2 ^ w * ((1 + w) ^ 4 + r)) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring_nf
    omega) using 1
  funext x z
  cases z <;> rfl

theorem Plan.distribute_net (p : Plan) (F : Type) [Field F] :
    BNet F p.distribute (10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r)) := by
  have k := BNet.family p.g (fun _ => batches p.idOf p.q p.t)
    (fun _ => batches_net F p.ids p.q p.t)
  apply (k.rename (.refl _) p.layout).mono
  rw [pow_add]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

structure Grid where
  g : ℕ
  b : ℕ
  r : ℕ
  orientation : Fin r
  ids : slots (word b) → Fin r
  disjoint : ∀ i, ids i ≠ orientation

namespace Grid

variable (p : Grid)

abbrev Ports := Idx p.g × Bus (Idx p.b) (Fin p.r)

def block (x : p.Ports → Bool) (i : Idx p.g) (j : Bus (Idx p.b) (Fin p.r)) : Bool := x (i, j)

noncomputable def idOf (v : Fin p.r → Bool) : Idx p.b :=
  Control.decode p.b (v ∘ p.ids)

def Valid (n : ℕ) (x : p.Ports → Bool) : Prop :=
  (∀ i, Aligned p.orientation p.idOf (p.block x i)) ∧
    (∑ i, (marked (p.block x i)).card) ≤ n

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  if ∀ i, Closed p.orientation (p.block x i) then 1 else 0

def Open (F : Type) [Field F] (h v m n : ℕ) : Prop :=
  ∃ (b : Wire) (e : p.Ports ≃ slots b) (f : Val (Tagged.inputs h (word v)) → Val b → F),
    Net F (Tagged.inputs h (word v)) b f m ∧
    (∀ x y, f x y ≠ 0 → p.Valid n (bits b y ∘ e)) ∧
    ∀ x, Tagged.tag F h (word v) x () = ∑ y, f x y * p.close F (bits b y ∘ e)

end Grid

def Plan.grid (p : Plan) : Grid :=
  ⟨p.g, p.width, p.layer.r, p.layer.orientation, p.ids, p.disjoint⟩

def GroupProtocol (F : Type) [Field F] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∃ Y : ℝ, 0 < Y ∧ ∃ B J : ℕ,
    ∀ A : ℕ, J ≤ A → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h : ℕ in Filter.atTop,
      ∃ (p : Grid) (m n : ℕ), (p.b : ℝ) ≤ τ * h ∧ B + 18 ≤ p.b ∧ p.g + p.b ≤ h + B ∧
        Y * (h : ℝ) ^ A ≤ p.r ∧ 1 + p.b ≤ p.r ∧ p.r ≤ h ^ A ∧
        (n : ℝ) * p.r ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A ∧
        (m : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ ∧ p.Open F h (h ^ A) m n

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

private theorem round_up (n : ℕ) (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have hk : 2 ^ k < n := Nat.pow_lt_of_lt_clog (by omega)
    rw [pow_succ]
    omega

private theorem reserve (g q B h n : ℕ) (hh : g + q ≤ h) (hn : n ≤ 2 ^ (g + (q + 18 + B))) :
    ∃ o, 1 ≤ o ∧ o ≤ g + (B + 36) ∧
      (n + 2 ^ g * 2 ^ q) * 131072 ≤ 2 ^ o * 2 ^ q ∧
      2 ^ o * 2 ^ (q + 18) * 2 ≤ 2 ^ 37 * (n + 2 ^ h) := by
  let N := n + 2 ^ g * 2 ^ q
  let a := Nat.clog 2 N
  have hq : q ≤ a := by
    have h : 2 ^ q ≤ N := by
      apply le_trans _ (Nat.le_add_left ..)
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    simpa [a, Nat.clog_pow] using Nat.clog_mono_right 2 h
  have ha : a ≤ g + (q + 18 + B) + 1 := by
    apply Nat.clog_le_of_le_pow
    have hl : 2 ^ (g + q) ≤ 2 ^ (g + (q + 18 + B)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hl
    rw [pow_succ]
    omega
  let o := 17 + a - q
  have he : 2 ^ o * 2 ^ q = 2 ^ 17 * 2 ^ a := by rw [← pow_add, show o + q = 17 + a by omega, pow_add]
  refine ⟨o, by omega, by omega, ?_, ?_⟩
  · rw [he, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) N)
  · have hp : N ≤ n + 2 ^ h := by
      unfold N
      rw [← pow_add]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hh) _
    have hs := (round_up N (by unfold N; positivity)).trans (Nat.mul_le_mul_left 2 hp)
    calc
      2 ^ o * 2 ^ (q + 18) * 2 = (2 ^ o * 2 ^ q) * 2 ^ 18 * 2 := by rw [pow_add]; ring
      _ = 2 ^ 36 * 2 ^ a := by rw [he]; ring
      _ ≤ 2 ^ 36 * (2 * (n + 2 ^ h)) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

theorem Grid.plan_exists (G : Grid) (h B n : ℕ)
    (hb : B + 18 ≤ G.b) (hc : G.g + G.b ≤ h + B) (hr : 1 + G.b ≤ G.r)
    (hn : n ≤ 2 ^ (G.g + G.b)) :
    ∃ p : Plan, p.grid = G ∧ p.layer.l ≤ G.b ∧ G.r ≤ p.layer.u ∧
      p.layer.u ≤ 2 * G.r ∧ p.g + p.t ≤ G.g + B + 36 ∧
      (n + 2 ^ G.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q ∧
      2 ^ p.layer.o * 2 ^ p.layer.l * p.layer.u ≤ 2 ^ 37 * (n + 2 ^ h) * G.r := by
  obtain ⟨g, b, r, orientation, ids, disjoint⟩ := G
  change B + 18 ≤ b at hb
  change g + b ≤ h + B at hc
  change 1 + b ≤ r at hr
  obtain ⟨q, hq⟩ : ∃ q, b = q + 18 + B := ⟨b - B - 18, by omega⟩
  subst b
  obtain ⟨o, ho, ht, hcap, hcost⟩ := reserve g q B h n (by omega) hn
  let l : Layer := ⟨q + 18, 2 * r, o, g + (B + 36) - o, B, r, orientation, by omega, ho, by omega⟩
  have he : o + (g + (B + 36) - o) = g + (B + 36) := by omega
  let f : Idx g × Idx (B + 36) ≃ Idx (o + (g + (B + 36) - o)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin, he, pow_add])
  let p : Plan := ⟨l, g, B + 36, q, f, by change q + 18 + B ≤ B + 36 + q; omega,
    le_rfl, ids, disjoint⟩
  refine ⟨p, rfl, Nat.le_add_right .., ?_, le_rfl, ?_, hcap, ?_⟩
  · change r ≤ 2 * r
    omega
  · exact (Nat.add_assoc g B 36).ge
  · change 2 ^ o * 2 ^ (q + 18) * (2 * r) ≤ 2 ^ 37 * (n + 2 ^ h) * r
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right r hcost

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {F : Type} [Field F] {h v m n : ℕ}

theorem Grid.Open.trim {G : Grid} (ho : G.Open F h v m n) :
    G.Open F h v m (min n (2 ^ (G.g + G.b))) := by
  obtain ⟨b, e, f, hf, hx, he⟩ := ho
  refine ⟨b, e, f, hf, fun x y hy => ?_, he⟩
  obtain ⟨ha, hb⟩ := hx x y hy
  refine ⟨ha, le_min hb ?_⟩
  trans ∑ _ : Idx G.g, 2 ^ G.b
  · exact Finset.sum_le_sum (fun _ _ => (Finset.card_le_card (Finset.subset_univ _)).trans_eq
      (Finset.card_fin _))
  · simp [pow_add]

theorem Plan.compile (p : Plan) (ho : p.grid.Open F h v m n)
    (hc : (n + 2 ^ p.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q) :
    ∃ m' ≤ m + 10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r),
      p.layer.Open F h v m' := by
  obtain ⟨b, e, f, hf, hv, hs⟩ := ho
  have hw (x y) (hne : f x y ≠ 0) : p.Valid (bits b y ∘ e) := by
    obtain ⟨ha, hb⟩ := hv x y hne
    exact ⟨ha, (Nat.mul_le_mul_right _ (Nat.add_le_add_right hb _)).trans hc⟩
  obtain ⟨t, ht, c, i, g, hg, hw, he⟩ := push hf e (p.distribute_net F)
    p.layer.Valid (p.close F) (p.layer.close F) (fun x y hy => p.distributed F _ (hw x y hy))
  exact ⟨t, ht, c, i, g, hg, hw, fun x => (hs x).trans (he x)⟩

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

private theorem Plan.capacity (p : Plan) : p.layer.o + p.layer.c = p.g + p.t := by
  have he := Fintype.card_congr p.partition
  simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add] at he
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) he.symm

private theorem Plan.expense (p : Plan) {h B A : ℕ} (hh : B + 36 ≤ h) (ha : 4 ≤ A)
    (hg : p.g + p.width ≤ h + B) (ht : p.g + p.t ≤ p.g + B + 36)
    (hu : p.layer.u ≤ 2 * p.layer.r) (hr : p.layer.r ≤ h ^ A) :
    10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * ((1 + p.width) ^ 4 + p.layer.r) + p.layer.work ≤
      1000000000 * 2 ^ (2 * B + 36) * 2 ^ h * h ^ A := by
  have scale : 2 ^ (p.g + p.t) * 2 ^ p.width ≤ 2 ^ (2 * B + 36) * 2 ^ h := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have big : h ≤ h ^ A := Nat.le_pow (by omega)
  have fourth : (1 + p.width) ^ 4 ≤ 81 * h ^ A := calc
    (1 + p.width) ^ 4 ≤ (3 * h) ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ = 81 * h ^ 4 := by ring
    _ ≤ 81 * h ^ A := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ha)
  have overhead : (1 + p.width) ^ 4 + p.layer.r ≤ 82 * h ^ A := by omega
  have inner : 1 + p.layer.o + p.layer.c + 2 ^ p.width * (1 + p.width + p.layer.u) ≤
      2 ^ p.width * (10 * h ^ A) := by
    have cap := p.capacity
    calc
      _ ≤ 2 ^ p.width * (1 + p.layer.o + p.layer.c) + 2 ^ p.width * (1 + p.width + p.layer.u) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) _
      _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hw : p.layer.work ≤ 2 ^ (p.g + p.t) * 2 ^ p.width * (10 * h ^ A) := by
    unfold Layer.work
    rw [p.capacity, Nat.add_assoc 1 p.layer.l, mul_assoc]
    exact Nat.mul_le_mul_left _ inner
  calc
    _ ≤ 10000000 * 2 ^ (p.g + p.t) * 2 ^ p.width * (82 * h ^ A) + 2 ^ (p.g + p.t) * 2 ^ p.width * (10 * h ^ A) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ overhead) hw
    _ = 820000010 * (2 ^ (p.g + p.t) * 2 ^ p.width) * h ^ A := by ring
    _ ≤ 1000000000 * (2 ^ (2 * B + 36) * 2 ^ h) * h ^ A :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) scale)
    _ = _ := by ring

private theorem Plan.installed (p : Plan) {n h A : ℕ} {C : ℝ}
    (hr : p.layer.r ≤ h ^ A)
    (hn : (n : ℝ) * p.layer.r ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A)
    (hc : 2 ^ p.layer.o * 2 ^ p.layer.l * p.layer.u ≤ 2 ^ 37 * (n + 2 ^ h) * p.layer.r) :
    (2 : ℝ) ^ p.layer.o * (2 : ℝ) ^ p.layer.l * p.layer.u ≤ (2 ^ 37 * (C + 1)) * (2 : ℝ) ^ h * (h : ℝ) ^ A := by
  have hv : (p.layer.r : ℝ) ≤ (h : ℝ) ^ A := by exact_mod_cast hr
  calc
    _ ≤ (2 : ℝ) ^ 37 * (n + (2 : ℝ) ^ h) * p.layer.r := by exact_mod_cast hc
    _ = (2 : ℝ) ^ 37 * (n * p.layer.r + (2 : ℝ) ^ h * p.layer.r) := by ring
    _ ≤ (2 : ℝ) ^ 37 * (C * (2 : ℝ) ^ h * (h : ℝ) ^ A + (2 : ℝ) ^ h * (h : ℝ) ^ A) := by gcongr
    _ = _ := by ring

private theorem absorb {s h A m D : ℕ} {ζ : ℝ} (hh : 0 < h)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ (ζ / 2))
    (hD : (↑(D + 2) : ℝ) ≤ (h : ℝ) ^ (ζ / 2)) (hcost : s ≤ m + D * 2 ^ h * h ^ A) :
    (s : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by
  have hd : (D : ℝ) + 2 ≤ (h : ℝ) ^ (ζ / 2) := by simpa using hD
  have hsquared : (h : ℝ) ^ (ζ / 2) + D ≤ (h : ℝ) ^ ζ := by
    have he : (h : ℝ) ^ ζ = (h : ℝ) ^ (ζ / 2) * (h : ℝ) ^ (ζ / 2) := by
      rw [← Real.rpow_add (by exact_mod_cast hh), add_halves]
    rw [he]
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  calc
    (s : ℝ) ≤ m + (D : ℝ) * (2 : ℝ) ^ h * (h : ℝ) ^ A := by exact_mod_cast hcost
    _ ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * ((h : ℝ) ^ (ζ / 2) + D) := by linarith only [hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquared (by positivity)

theorem open_of_groups {F : Type} [Field F] (hg : GroupProtocol F) : OpenProtocol F := by
  obtain ⟨C, hC, H⟩ := hg
  refine ⟨2 ^ 37 * (C + 1), by linarith, fun τ hτ => ?_⟩
  obtain ⟨Y, hY, B, J, hJ⟩ := H τ hτ
  refine ⟨Y, hY, J + 4, fun A hA ζ hζ => ?_⟩
  let D := 1000000000 * 2 ^ (2 * B + 36)
  have grow := (tendsto_rpow_atTop (half_pos hζ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hJ A (by omega) _ (half_pos hζ), grow.eventually_ge_atTop (D + 2 : ℕ),
    Filter.eventually_ge_atTop (B + 36)] with h Hh hD hh
  obtain ⟨G, m, n, hl, hb, hcap, hwidth, hr, hr', hn, hm, ho⟩ := Hh
  obtain ⟨p, rfl, hle, hu, hu', hpt, hp, hv⟩ :=
    G.plan_exists h B (min n (2 ^ (G.g + G.b))) hb hcap hr (min_le_right ..)
  obtain ⟨s, hs, hs'⟩ := p.compile ho.trim hp
  refine ⟨p.layer, s, le_trans (by exact_mod_cast hle) hl,
    hwidth.trans (by exact_mod_cast hu), ?_, ?_, hs'⟩
  · apply p.installed hr' hn
    exact hv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left ..) _)))
  · have hcost : s + p.layer.work ≤ m + D * 2 ^ h * h ^ A := by
      have he := p.expense hh (by omega : 4 ≤ A) hcap hpt hu' hr'
      exact (Nat.add_le_add_right hs _).trans ((Nat.add_assoc ..).le.trans (Nat.add_le_add_left he m))
    exact absorb (by omega) hm hD hcost

end OAI.LinearAlgebra.MatrixExponent.Install
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring

abbrev Row (w : ℕ) := Format.pair (.addr w) (.pair .bit .bit)

abbrev Tape (j w : ℕ) := Format.vec j (Row w)

variable {j w : ℕ}

def cells (x : (Tape j w).obj) : ℕ → B w → Bool
  | 0 => fun _ => false
  | n + 1 => if h : n < 2 ^ j then
      Function.update (cells x n) (x ⟨n, h⟩).1 (x ⟨n, h⟩).2.2
    else cells x n

def Valid (x : (Tape j w).obj) : Prop :=
  ∀ i, (x i).2.1 = cells x i.val (x i).1

instance (x : (Tape j w).obj) : Decidable (Valid x) := by unfold Valid; infer_instance

theorem written (x : (Tape j w).obj) (i : B j) :
    cells x (i.val + 1) (x i).1 = (x i).2.2 := by
  rw [cells, dite_eq_left i.isLt, Function.update_self]

theorem unchanged (x : (Tape j w).obj) (a : B w) {start stop : ℕ} (h : start ≤ stop)
    (hn : ∀ i : B j, start ≤ i.val → i.val < stop → (x i).1 ≠ a) :
    cells x stop a = cells x start a := by
  induction stop, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hh := ih (fun i h₁ h₂ => hn i h₁ (by omega))
    rw [cells]
    split
    · rename_i hi
      rw [Function.update_of_ne (hn ⟨n, hi⟩ h (Nat.lt_succ_self n)).symm]
      exact hh
    · exact hh

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring

abbrev Source (X : Type) (j : ℕ) := X ⊕ (Bool ⊕ B j)

def Available {X : Type} {j : ℕ} (i : B j) : Source X j → Prop
  | .inr (.inr k) => k < i
  | _ => True

structure Program (X : Type) (j w r : ℕ) where
  address : B j → slots (word w) → Source X j
  args : B j → Fin r → Source X j
  instruction : B j → (Fin r → Bool) → Bool → Bool × Bool
  address_ready : ∀ i k, Available i (address i k)
  args_ready : ∀ i k, Available i (args i k)

abbrev Trace (j : ℕ) := B j → Fin 3 → Bool

variable {X : Type} {j w r : ℕ}

def signal (x : X → Bool) (t : Trace j) : Source X j → Bool :=
  Sum.elim x (Sum.elim id (fun i => t i 2))

namespace Program
variable (P : Program X j w r) (x : X → Bool)

def addr (t : Trace j) (i : B j) : B w := Control.decode w (signal x t ∘ P.address i)

def tape (t : Trace j) : (Tape j w).obj := fun i => (P.addr x t i, t i 0, t i 1)

def obeys (t : Trace j) : Prop :=
  Valid (P.tape x t) ∧
    ∀ i, (t i 1, t i 2) = P.instruction i (signal x t ∘ P.args i) (t i 0)

private def row (i : B j) (t : Trace j) : Fin 3 → Bool :=
  let a := cells (P.tape x t) i.val (P.addr x t i)
  let b := P.instruction i (signal x t ∘ P.args i) a
  ![a, b.1, b.2]

private theorem obeys_iff (t : Trace j) : P.obeys x t ↔ ∀ i, t i = P.row x i t := by
  constructor
  · rintro ⟨ht, he⟩ i
    have h := ht i
    change t i 0 = cells (P.tape x t) i.val (P.addr x t i) at h
    dsimp only [row]
    rw [← h, ← he i]
    funext k
    fin_cases k <;> rfl
  · intro h
    constructor
    · intro i
      exact congrFun (h i) 0
    · intro i
      rw [h i]
      rfl

private theorem cells_congr {u v : (Tape j w).obj} (n : ℕ)
    (h : ∀ i : B j, i.val < n → u i = v i) : cells u n = cells v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cells, cells, ih (fun i hi => h i (by omega))]
    split <;> rename_i hn
    · rw [h ⟨n, hn⟩ (Nat.lt_succ_self _)]
    · rfl

private theorem row_congr {t u : Trace j} (i : B j)
    (h : ∀ k, k < i → t k = u k) : P.row x i t = P.row x i u := by
  have hs (k : B j) (hk : k ≤ i) (z : Source X j) (hz : Available k z) :
      signal x t z = signal x u z := by
    rcases z with z | z | z
    · rfl
    · rfl
    · exact congrFun (h _ (lt_of_lt_of_le hz hk)) _
  have ha (k : B j) (hk : k ≤ i) : P.addr x t k = P.addr x u k := by
    unfold addr
    congr 1
    exact funext (fun z => hs k hk _ (P.address_ready k z))
  have hm : cells (P.tape x t) i.val = cells (P.tape x u) i.val := by
    apply cells_congr
    intro k hk
    change k < i at hk
    simp only [tape, ha k hk.le, h k hk]
  have he : signal x t ∘ P.args i = signal x u ∘ P.args i :=
    funext fun z => hs i le_rfl _ (P.args_ready i z)
  simp only [row, hm, ha i le_rfl, he]

def run (i : B j) : Fin 3 → Bool :=
  P.row x i (fun k => if k < i then run k else fun _ => false)
termination_by i.val

theorem run_obeys : P.obeys x (P.run x) := by
  apply (P.obeys_iff x _).mpr
  intro i
  rw [run]
  exact P.row_congr x i (fun k hk => ite_eq_left hk)

theorem unique {t : Trace j} (h : P.obeys x t) : t = P.run x := by
  have h₁ := (P.obeys_iff x t).mp h
  have h₂ := (P.obeys_iff x _).mp (P.run_obeys x)
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => rw [h₁, h₂, P.row_congr x i ih]

def eval : Source X j → Bool := signal x (P.run x)

end Program
end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring

variable {j w : ℕ} (x : (Tape j w).obj)

def order : Equiv.Perm (B j) := permutation (fun i => (x i).1) (fun _ => true)

def sorted : (Tape j w).obj := x ∘ order x

private theorem earlier (i k : B j) :
    i < k ↔ (sorted x i).1 < (sorted x k).1 ∨
      (sorted x i).1 = (sorted x k).1 ∧ order x i < order x k := by
  let f := fun i : B j => toLex (false, toLex ((x i).1, i))
  have hi : Function.Injective f := fun _ _ h => congrArg (fun t => t.2.2) h
  have hm : StrictMono (f ∘ order x) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hi.comp (order x).injective)
  rw [← hm.lt_iff_lt]
  simp [f, sorted, Prod.Lex.toLex_lt_toLex]

def prev (i : B j) : B j := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private theorem previous (i k : B j) (hk : k < order x i) (he : (x k).1 = (sorted x i).1) :
    0 < i.val ∧ (sorted x (prev i)).1 = (sorted x i).1 ∧ k ≤ order x (prev i) := by
  let t := (order x).symm k
  have ht : order x t = k := (order x).apply_symm_apply k
  have he' : (sorted x t).1 = (sorted x i).1 := by rw [sorted, Function.comp_apply, ht]; exact he
  have hi : t < i := (earlier x t i).mpr (.inr ⟨he', ht.trans_lt hk⟩)
  change t.val < i.val at hi
  have hpos : 0 < i.val := by omega
  have hpred : t ≤ prev i := by change t.val ≤ i.val - 1; omega
  have hpred' : prev i < i := by change i.val - 1 < i.val; omega
  have hu : (sorted x (prev i)).1 ≤ (sorted x i).1 := by
    rcases (earlier x _ _).mp hpred' with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨hpos, ?_⟩
  rcases hpred.eq_or_lt with heq | hl
  · rw [← heq, ht]; exact ⟨he', le_rfl⟩
  rcases (earlier x _ _).mp hl with h | h
  · exact (hu.not_gt (he' ▸ h)).elim
  · exact ⟨h.1.symm.trans he', ht.symm.le.trans h.2.le⟩

def expected (i : B j) : Bool :=
  if 0 < i.val ∧ (x (prev i)).1 = (x i).1 then (x (prev i)).2.2 else false

private theorem before (i : B j) :
    cells x (order x i).val (sorted x i).1 = expected (sorted x) i := by
  unfold expected
  split
  · rename_i h
    have hp : prev i < i := by change i.val - 1 < i.val; omega
    have htime := ((earlier x _ _).mp hp).resolve_left (not_lt_of_ge h.2.ge)
    rw [unchanged x _ (Nat.succ_le_of_lt htime.2) (by
      intro k hk hk' he
      have ht : k.val ≤ (order x (prev i)).val := (previous x i k hk' he).2.2
      omega), ← h.2]
    exact written x _
  · rename_i h
    rw [unchanged x _ (Nat.zero_le _) (by
      intro k _ hk he
      obtain ⟨h₁, h₂, _⟩ := previous x i k hk he
      exact h ⟨h₁, h₂⟩)]
    rfl

theorem valid_iff : Valid x ↔ ∀ i, (sorted x i).2.1 = expected (sorted x) i := by
  simp_rw [← before]
  constructor
  · exact fun h i => h (order x i)
  · intro h i
    obtain ⟨k, rfl⟩ := (order x).surjective i
    exact h k

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring

variable (F : Type) [Field F] (j w : ℕ)

private theorem tape_width : (Tape j w).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
  simp only [Tape, Row, Format.width_vec, Format.width_pair, Format.width_addr, pow_one]
  rw [Format.width_bit]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem cheap_sorted : Cheap F j (j + w + 2) (Tape j w) (Tape j w) sorted 43 := by
  have ha : (Format.vec j (.addr w)).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
    simp only [Format.width_vec, Format.width_addr, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have hb : (Format.vec j .bit).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have pick : Cheap F j (j + w + 2) (Tape j w) (.vec j (.addr w)) (fun x i => (x i).1) 2 :=
    Cheap.project F (tape_width _ _) ha (fun i => (i.1, .inl i.2)) (fun _ _ => rfl)
  have mark := Cheap.const F (tape_width j w) hb (fun _ => true)
  have perm := (pick.pair mark).comp ((cheap_permutation F j w).widen (l := j + w + 2) (by omega))
  have read := Cheap.lookup F j (j + w + 2) (Row w) (by omega) (by simp [Row])
  have H := ((Cheap.id F (tape_width j w)).pair perm).comp read
  simp only [Function.comp_def] at H
  exact H

private abbrev Test := Format.pair (.pair (.addr w) (.addr w)) (.pair .bit .bit)

private def neighbors (x : (Tape j w).obj) (i : B j) : (Test w).obj :=
  (((x (prev i)).1, (x i).1), ((x i).2.1, (x (prev i)).2.2))

private theorem test_width : (Test w).width ≤ (100 + (j + w + 2)) ^ 2 := by
  simp only [Test, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_neighbors : Cheap F j (j + w + 2) (Tape j w) (.vec j (Test w))
    (neighbors j w) 3 := by
  have ha : (Tape j w).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 2 :=
    (tape_width _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hb : (Format.vec j (Test w)).width ≤ 2 ^ j * (100 + (j + w + 2)) ^ 2 := by
    rw [Format.width_vec]
    exact Nat.mul_le_mul_left _ (test_width j w)
  let e : (Format.vec j (Test w)).pins → (Tape j w).pins
    | (i, .inl (.inl a)) => (prev i, .inl a)
    | (i, .inl (.inr a)) => (i, .inl a)
    | (i, .inr (.inl a)) => (i, .inr (.inl a))
    | (i, .inr (.inr a)) => (prev i, .inr (.inr a))
  apply Cheap.project F ha hb e
  rintro x ⟨i, (a | a) | (a | a)⟩ <;> rfl

private def test (i : B j) (x : (Test w).obj) : Bool :=
  decide (x.2.1 = if 0 < i.val ∧ x.1.1 = x.1.2 then x.2.2 else false)

private theorem cheap_test (i : B j) : Cheap F 0 (j + w + 2) (Test w) .bit (test j w i) 2 := by
  let g := fun x : Bool × Bool × Bool => decide (x.2.1 = if 0 < i.val ∧ x.1 then x.2.2 else false)
  have hc := (numeric_eq F w).par (Circuit.id F (.pair .bit .bit))
  have ho := hc.comp (small (F := F) (A := .pair .bit (.pair .bit .bit)) (by simp) g)
  have he : Circuit F (Test w) .bit (test j w i) (2 * w + 1 + 2 + 200) := by
    rw [Format.width_pair .bit .bit, Format.width_bit] at ho
    convert ho using 1
    funext x
    simp only [test, g, Function.comp_apply, Prod.map, decide_eq_true_eq]
  refine ⟨_, he, ?_⟩
  simp only [Test, Format.width_pair, Format.width_addr, pow_zero, one_mul]
  rw [Format.width_bit]
  ring_nf
  omega

def checks (x : (Tape j w).obj) (i : B j) : Bool :=
  decide ((sorted x i).2.1 = expected (sorted x) i)

theorem cheap_checks : Cheap F j (j + w + 2) (Tape j w) (.vec j .bit) (checks j w) 45 :=
  ((cheap_sorted F j w).comp (cheap_neighbors F j w)).comp (Cheap.map _ (cheap_test F j w))

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring Install

private theorem estimate (j w : ℕ) :
    2 ^ j * (100 + (j + w + 2)) ^ 45 + 2 ^ j * 16 ≤ 2 ^ j * (100 + j + w) ^ 100 := by
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  let k := 100 + j + w
  have hk : 100 ≤ k := by unfold k; omega
  have hh : 100 + (j + w + 2) ≤ k ^ 2 := by unfold k; ring_nf; omega
  calc
    _ ≤ (k ^ 2) ^ 45 + 16 := Nat.add_le_add_right (Nat.pow_le_pow_left hh _) _
    _ = k ^ 90 + 16 := by rw [← pow_mul]
    _ ≤ k ^ 90 * k := by
      have h : 0 < k ^ 90 := pow_pos (by omega) _
      generalize k ^ 90 = v at h ⊢
      nlinarith
    _ ≤ k ^ 100 := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide)

theorem weight (F : Type) [Field F] (j w : ℕ) :
    Weight F (fun b => if Valid ((Tape j w).code.symm b) then 1 else 0)
      (2 ^ j * (100 + j + w) ^ 100) := by
  let pin : (Unit → Bool) → F := fun x => if x () then 1 else 0
  have hp : Weight F pin 16 := Weight.dense F Unit pin
  obtain ⟨m, hm, hb⟩ := cheap_checks F j w
  have hn : m + 2 ^ j * 16 ≤ 2 ^ j * (100 + j + w) ^ 100 :=
    (Nat.add_le_add_right ((Nat.le_add_left _ _).trans hb) _).trans (estimate j w)
  have h := (BNet.weight hm (hp.prod j)).mono hn
  convert h using 1
  funext b
  let x := (Tape j w).code.symm b
  change (if Valid x then (1 : F) else 0) = ∏ i : B j, if checks j w x i then 1 else 0
  by_cases hx : Valid x
  · have hc (i : B j) : checks j w x i = true := decide_eq_true ((valid_iff x).mp hx i)
    simp only [hx, hc, ite_true, Finset.prod_const_one]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt (valid_iff x).mpr hx)
    rw [ite_eq_right hx]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [checks, hi])

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring Install
open scoped Classical

variable {X F D : Type} [Field F] {Z : D → Type} {j w r : ℕ}

private abbrev Hidden (j : ℕ) := Bool ⊕ (B j × Fin 3)

private def emit (t : Trace j) : Hidden j → Bool := Sum.elim id (Function.uncurry t)
private def decode (y : Hidden j → Bool) : Trace j := fun i k => y (.inr (i, k))
private def ref : Source X j → X ⊕ Hidden j :=
  Sum.map id (Sum.map id (fun i => (i, 2)))

private theorem read_ref (x : X → Bool) (t : Trace j) (a : Source X j) :
    Sum.elim x (emit t) (ref a) = signal x t a := by rcases a with a | a | a <;> rfl

private abbrev Tasks (j : ℕ) (D : Type) := Option (Option (B j ⊕ D))

private abbrev ports (j w r : ℕ) (Z : D → Type) : Tasks j D → Type
  | none => Bool
  | some none => (Tape j w).pins
  | some (some (.inl _)) => Fin r ⊕ Fin 3
  | some (some (.inr d)) => Z d

private instance [∀ d, Fintype (Z d)] (k : Tasks j D) : Fintype (ports j w r Z k) := by
  rcases k with _ | (_ | (i | d)) <;> unfold ports <;> infer_instance

namespace Program
variable (P : Program X j w r)
    (data : (d : D) → (Z d → Bool) → F) (tap : (d : D) → Z d → Source X j)

private def wiring : (k : Tasks j D) → ports j w r Z k → X ⊕ Hidden j
  | none, b => .inr (.inl b)
  | some none, (i, .inl a) => ref (P.address i a)
  | some none, (i, .inr (.inl _)) => .inr (.inr (i, 0))
  | some none, (i, .inr (.inr _)) => .inr (.inr (i, 1))
  | some (some (.inl i)), .inl a => ref (P.args i a)
  | some (some (.inl i)), .inr k => .inr (.inr (i, k))
  | some (some (.inr d)), a => ref (tap d a)

private def factor : (k : Tasks j D) → (ports j w r Z k → Bool) → F
  | none, y => if y = id then 1 else 0
  | some none, y => if Valid ((Tape j w).code.symm y) then 1 else 0
  | some (some (.inl i)), y =>
    if (y (.inr 1), y (.inr 2)) = P.instruction i (y ∘ Sum.inl) (y (.inr 0)) then 1 else 0
  | some (some (.inr d)), y => data d y

private theorem tape_layout (x : X → Bool) (t : Trace j) :
    (Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)) = P.tape x t := by
  apply (Tape j w).code.injective
  rw [Equiv.apply_symm_apply]
  funext ⟨i, a⟩
  rcases a with a | a | a
  · change Sum.elim x (emit t) (ref (P.address i a)) =
      (Control.decode w).symm (P.addr x t i) a
    rw [read_ref, addr, Equiv.symm_apply_apply]
    rfl
  · rfl
  · rfl

private theorem gate_layout (x : X → Bool) (t : Trace j) (i : B j) :
    P.factor data (some (some (.inl i))) (Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) =
      if (t i 1, t i 2) = P.instruction i (signal x t ∘ P.args i) (t i 0) then 1 else 0 := by
  have he : (Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) ∘ Sum.inl =
      signal x t ∘ P.args i := funext fun _ => read_ref _ _ _
  change (if (t i 1, t i 2) = P.instruction i
    ((Sum.elim x (emit t) ∘ P.wiring tap (some (some (.inl i)))) ∘ Sum.inl) (t i 0)
    then (1 : F) else 0) = _
  rw [he]

variable [Fintype D]

def products (x : X → Bool) : F := ∏ d, data d (P.eval x ∘ tap d)

private theorem only_execution (x : X → Bool) (y : Hidden j → Bool)
    (h : ∏ i, P.factor data i (Sum.elim x y ∘ P.wiring tap i) ≠ 0) : y = emit (P.run x) := by
  have he (i) : P.factor data i (Sum.elim x y ∘ P.wiring tap i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have hc : y ∘ Sum.inl = id := by
    have hh := he none
    change (if y ∘ Sum.inl = id then (1 : F) else 0) ≠ 0 at hh
    by_contra! hn
    exact hh (ite_eq_right hn)
  let t := decode y
  have hy : y = emit t := by
    funext k
    rcases k with b | ⟨i, l⟩
    · exact congrFun hc b
    · rfl
  rw [hy] at he ⊢
  apply congrArg emit
  apply P.unique x
  constructor
  · have h' := he (some none)
    change (if Valid ((Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)))
      then (1 : F) else 0) ≠ 0 at h'
    rw [tape_layout] at h'
    by_contra hn
    exact h' (ite_eq_right hn)
  · intro i
    have h' := he (some (some (.inl i)))
    rw [gate_layout] at h'
    by_contra! hn
    exact h' (ite_eq_right hn)

private theorem run_product (x : X → Bool) :
    ∏ i, P.factor data i (Sum.elim x (emit (P.run x)) ∘ P.wiring tap i) = P.products data tap x := by
  let t := P.run x
  let f := fun i => P.factor data i (Sum.elim x (emit t) ∘ P.wiring tap i)
  have hc : f none = 1 := by
    change (if (id : Bool → Bool) = id then (1 : F) else 0) = 1
    rw [ite_eq_left rfl]
  have ht : f (some none) = 1 := by
    change (if Valid ((Tape j w).code.symm (Sum.elim x (emit t) ∘ P.wiring tap (some none)))
      then (1 : F) else 0) = 1
    rw [tape_layout, ite_eq_left (P.run_obeys x).1]
  have hi (i : B j) : f (some (some (.inl i))) = 1 := by
    unfold f
    rw [gate_layout, ite_eq_left ((P.run_obeys x).2 i)]
  have hd (d : D) : f (some (some (.inr d))) = data d (P.eval x ∘ tap d) :=
    congrArg (data d) (funext fun _ => read_ref x t _)
  change ∏ i, f i = _
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_sum_type]
  simp only [hc, ht, hi, hd, Finset.prod_const_one, one_mul, products]

variable [Fintype X] [∀ d, Fintype (Z d)]

def expense (j w r : ℕ) : ℕ :=
  2 ^ j * (3 + 4 * (100 + j + w) ^ 100 + 32 * 2 ^ (r + 3)) + 130

theorem build {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u) (cost : D → ℕ)
    (hc : ∀ d, WideWeight F u L (data d) (cost d)) :
    WideWeight F u L (P.products data tap) (9 * (Fintype.card X + expense j w r + ∑ d, cost d)) := by
  let m : Tasks j D → ℕ
    | none => 128
    | some none => 4 * (2 ^ j * (100 + j + w) ^ 100)
    | some (some (.inl _)) => 32 * 2 ^ (r + 3)
    | some (some (.inr d)) => cost d
  have hh (i) : WideWeight F u L (P.factor data i) (m i) := by
    rcases i with _ | (_ | (i | d))
    · exact of_weight hu (Weight.dense F Bool _)
    · exact of_weight hu (RAM.weight F j w)
    · have := of_weight (L := L) hu (Weight.dense F (Fin r ⊕ Fin 3) (P.factor data (some (some (.inl i)))))
      simpa only [m, Fintype.card_sum, Fintype.card_fin, ← mul_assoc, show 4 * 8 = 32 from rfl] using this
    · exact hc d
  have he : weightedSum (P.factor data) (P.wiring tap) = P.products data tap := by
    funext x
    unfold weightedSum
    rw [Finset.sum_eq_single (emit (P.run x))]
    · exact P.run_product data tap x
    · exact fun y _ hy => not_ne_iff.mp (mt (P.only_execution data tap x y) hy)
    · simp
  have h := wide_sum (P.factor data) (P.wiring tap) m hu hh
  rw [he] at h
  intro a i
  obtain ⟨n, hn, ht⟩ := h a i
  refine ⟨n, hn.trans ?_, ht⟩
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [Hidden, m, expense, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  generalize (100 + j + w) ^ 100 = q
  ring_nf
  omega

end Program
end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Coloring Install
open scoped Classical

abbrev token (b : ℕ) := Format.pair .bit (.pair (.addr (b + 1)) (.vec b .bit))

def tokenValue {F : Type} [Field F] (U : ℕ) (W : List Bool → F) (b : ℕ) :
    (token b).obj → F :=
  fun (active, n, x) => if !active then 1 else
    if n.val ≤ U ∧ n.val ≤ 2 ^ b then W ((List.ofFn x).take n.val) else 0

private theorem token_width (b : ℕ) : (token b).width ≤ 4 * 2 ^ b := by
  simp only [token, Format.width_pair, Format.width_vec]
  rw [Format.width_bit, Format.width_addr]
  have := Nat.lt_two_pow_self (n := b)
  omega

def ceiling (U : ℕ) := Nat.clog 2 (U + 1)
abbrev Calls (t U : ℕ) := Slot t t (ceiling U)

variable {F : Type} [Field F] (U : ℕ) (W : List Bool → F)

private def sites (b : ℕ) : (token b).pins ≃ slots (word (token b).width) :=
  Fintype.equivOfCardEq (by simp [Format.width])

def label (b : ℕ) : Table F :=
  ⟨word (token b).width, .unit,
    fun x _ => tokenValue U W b ((token b).code.symm (bits (word (token b).width) x ∘ sites b))⟩

def labels : Set (Table F) := label U W '' Set.Iic (ceiling U)

theorem label_cost {b : ℕ} (hb : b ≤ ceiling U) :
    WideWeight F (8 * (U + 1)) (labels U W) (tokenValue U W b ∘ (token b).code.symm) (5 * 2 ^ b) := by
  have h₁ : 2 ^ b ≤ 2 * (U + 1) :=
    (Nat.pow_le_pow_right (by decide) hb).trans (pow_clog_le_twice (by omega))
  have hw := token_width b
  let a := word (token b).width
  let f := fun (x : Val a) (_ : Val .unit) =>
    tokenValue U W b ((token b).code.symm (bits a x ∘ sites b))
  have hn : Wide F (8 * (U + 1)) (labels U W) a .unit f (1 + wd a) := by
    apply Wide.table
    · simp only [a, wd_word, wd, add_zero]
      omega
    · exact .inr ⟨b, hb, rfl⟩
  intro c e
  refine ⟨1 + wd a, ?_, ?_⟩
  · show 1 + wd a ≤ 5 * 2 ^ b
    rw [show wd a = (token b).width from wd_word _]
    have := Nat.two_pow_pos b
    omega
  · simpa [f, Function.comp_def] using hn.pre (rewire_reindex ((sites b).symm.trans e))

structure Processor (a : Wire) (t U : ℕ) where
  clock : ℕ
  addressBits : ℕ
  fanIn : ℕ
  program : Program (slots a) clock addressBits fanIn
  accept : Source (slots a) clock
  call : ∀ s : Calls t U, (token s.1.val).pins → Source (slots a) clock

variable {a : Wire} {t U : ℕ}
namespace Processor
variable (p : Processor a t U)

def cost := 9 * (wd a + Program.expense p.clock p.addressBits p.fanIn + 64 +
  10 * (ceiling U + 1) * t)

def value (x : slots a → Bool) : F :=
  let y := p.program.eval x
  if y p.accept then ∏ s : Calls t U, tokenValue U W s.1.val
    ((token s.1.val).code.symm (y ∘ p.call s)) else 0

private abbrev pins (k : Option (Calls t U)) : Type :=
  match k with
  | none => Unit
  | some s => (token s.1.val).pins

private instance (k : Option (Calls t U)) : Fintype (pins k) := by
  cases k <;> unfold pins <;> infer_instance

theorem build : WideWeight F (8 * (U + 1)) (labels U W) (p.value W) p.cost := by
  let data : (i : Option (Calls t U)) → (pins i → Bool) → F
    | none, x => if x () then 1 else 0
    | some s, x => tokenValue U W s.1.val ((token s.1.val).code.symm x)
  let tap : (i : Option (Calls t U)) → pins i → Source (slots a) p.clock
    | none, _ => p.accept
    | some s, i => p.call s i
  let c : Option (Calls t U) → ℕ
    | none => 64
    | some s => 5 * capacity s
  have hu : 3 ≤ 8 * (U + 1) := by omega
  have hc (k) : WideWeight F (8 * (U + 1)) (labels U W) (data k) (c k) := by
    cases k with
    | none => exact of_weight hu (Weight.dense F Unit _)
    | some s => exact label_cost U W (Nat.lt_succ_iff.mp s.1.isLt)
  have hv : p.program.products data tap = p.value W := by
    funext x
    unfold Program.products value
    rw [Fintype.prod_option]
    simp only [data, tap, Function.comp_apply, ite_mul, one_mul, zero_mul]
  have hn := p.program.build data tap hu c hc
  rw [hv, MatrixExponent.card_slots, Fintype.sum_option] at hn
  intro b e
  obtain ⟨n, h, he⟩ := hn b e
  refine ⟨n, h.trans ?_, he⟩
  simp only [c, cost, ← Finset.mul_sum]
  have hb := sum_capacity t t (ceiling U)
  linarith only [hb]

end Processor
end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open scoped Classical
variable {F : Type} [Field F] {n t U : ℕ}

def callCharge (x : List Bool) := max 1 x.length

def emptyToken (b : ℕ) : (token b).obj := (false, 0, fun _ => false)

def encodeToken (b : ℕ) (x : List Bool) : (token b).obj :=
  if h : x.length < 2 ^ (b + 1) then
    (true, ⟨x.length, h⟩, fun i => x[i.val]?.getD false)
  else emptyToken b

theorem tokenValue_encode (W : List Bool → F) (b : ℕ) (x : List Bool)
    (hx : x.length ≤ U) (hb : x.length ≤ 2 ^ b) :
    tokenValue U W b (encodeToken b x) = W x := by
  have hn : x.length < 2 ^ (b + 1) := lt_of_le_of_lt hb (by rw [pow_succ]; have := Nat.two_pow_pos b; omega)
  simp only [encodeToken, dite_eq_left hn, tokenValue, Bool.not_true, Bool.false_eq_true, ite_false,
    hx, hb, and_self, ite_true]
  congr 1
  apply List.ext_getElem
  · simp [hb]
  · intro i h₁ h₂
    simp [h₂]

def Issuance (x : Fin n → List Bool) (p : Calls t U → Fin (n + 1)) : Prop :=
  ∀ b : Fin (ceiling U + 1), OrderedSeats (bucket (fun i => callCharge (x i)) b)
    (fun s => p ⟨b, s⟩)

theorem unique_issuance (x : Fin n → List Bool) (h : ∑ i, callCharge (x i) ≤ t) :
    ∃! p : Calls t U → Fin (n + 1), Issuance x p := by
  have hp (i : Fin n) : 1 ≤ callCharge (x i) := le_max_left _ _
  have hn : n ≤ t := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)).trans h
  have hh (b : Fin (ceiling U + 1)) := unique_seats (n := seats t t b)
    (bucket (fun i => callCharge (x i)) b.val)
    ((bucket_capacity hp h b.val).trans (min_le_min_right _ hn))
  let p := fun s : Calls t U => (hh s.1).choose s.2
  refine ⟨p, fun b => (hh b).choose_spec.1, ?_⟩
  intro q hq
  funext ⟨b, i⟩
  exact congrFun ((hh b).choose_spec.2 _ (hq b)) i

variable {x : Fin n → List Bool} {p : Calls t U → Fin (n + 1)}

private theorem Issuance.index (h : Issuance x p) {i s} (he : p s = i.castSucc) :
    Nat.clog 2 (callCharge (x i)) = s.1.val := by
  have hh := ((h s.1).2.1 i).mp ⟨s.2, he⟩
  simpa [bucket] using hh

theorem Issuance.covers (h : Issuance x p) (hu : ∀ i, (x i).length ≤ U) (i : Fin n) :
    ∃! s, p s = i.castSucc := by
  have hb : Nat.clog 2 (callCharge (x i)) ≤ ceiling U := by
    apply Nat.clog_mono_right
    exact max_le (by omega) ((hu i).trans (Nat.le_succ _))
  let b : Fin (ceiling U + 1) := ⟨_, Nat.lt_succ_of_le hb⟩
  obtain ⟨s, hs⟩ := ((h b).2.1 i).mpr (by simp [bucket, b])
  refine ⟨⟨b, s⟩, hs, ?_⟩
  rintro ⟨d, z⟩ hz
  have hd : d = b := Fin.ext (h.index hz).symm
  subst d
  have he : z = s := (h b).2.2 _ _ (hz.trans hs.symm) (hz.trans_ne (Fin.castSucc_ne_last i))
  rw [he]

def tokens (x : Fin n → List Bool) (p : Calls t U → Fin (n + 1)) (s : Calls t U) :
    (token s.1.val).obj :=
  Fin.lastCases (emptyToken _) (fun i => encodeToken _ (x i)) (p s)

theorem Issuance.product (h : Issuance x p) (hu : ∀ i, (x i).length ≤ U) (W : List Bool → F) :
    (∏ s, tokenValue U W s.1.val (tokens x p s)) = ∏ i, W (x i) := by
  have he (s : Calls t U) : tokenValue U W s.1.val (tokens x p s) =
      ∏ i : Fin n, if p s = i.castSucc then W (x i) else 1 := by
    by_cases hn : p s = Fin.last n
    · simp [tokens, hn, emptyToken, tokenValue, Ne.symm (Fin.castSucc_ne_last _)]
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hn
    have hb : (x i).length ≤ 2 ^ s.1.val := by
      rw [← h.index hi.symm]
      exact (le_max_right _ _).trans (Nat.le_pow_clog (by decide) _)
    simp [tokens, ← hi, tokenValue_encode W _ _ (hu i) hb]
  simp_rw [he]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨s, hs, hu⟩ := h.covers hu i
  rw [Finset.prod_eq_single s]
  · exact ite_eq_left hs
  · intro z _ hz
    exact ite_eq_right (mt (hu z) hz)
  · simp

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open Install
open scoped Classical
variable {F : Type} [Field F] {A D : Format} {f : A.obj → D.obj} {j k c : ℕ}

def graph (F : Type) [Field F] (A D : Format) (f : A.obj → D.obj)
    (z : A.pins ⊕ D.pins → Bool) : F :=
  if f (A.code.symm (z ∘ Sum.inl)) = D.code.symm (z ∘ Sum.inr) then 1 else 0

theorem Cheap.weight (h : Cheap F j k A D f c) :
    Weight F (graph F A D f) (2 ^ j * (100 + k) ^ c) := by
  obtain ⟨m, hf, hm⟩ := h
  let a := word A.width
  let b := word D.width
  let i : A.pins ≃ slots a := Fintype.equivOfCardEq (by simp [a, Format.width])
  let l : D.pins ≃ slots b := Fintype.equivOfCardEq (by simp [b, Format.width])
  obtain ⟨v, hv, hf⟩ := hf a b i l
  have hb : wd b = D.width := wd_word _
  apply Weight.of_layout (a := .pair a b) (i.sumCongr l)
  refine ⟨v + wd b, by omega, ?_⟩
  have hu (k : Val a → Val b → F) (hk : Net F a b k v) :
      Net F (.pair a b) .unit (fun x _ => k x.1 x.2) (v + wd b) := by
    have both := (hk.par (Tagged.cap b)).pre (.assoc a b b)
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
      (both.post (.swap _ _)).trace
  convert hu _ hf using 1
  funext z _
  have he (u : D.obj) : u = D.code.symm (bits b z.2 ∘ l) ↔
      (bits b).symm (D.code u ∘ l.symm) = z.2 := by
    rw [Equiv.eq_symm_apply, Equiv.symm_apply_eq]
    simp only [funext_iff, Function.comp_apply]
    exact ⟨fun h t => by simpa using h (l.symm t), fun h t => by simpa using h (l t)⟩
  change (if f (A.code.symm (bits a z.1 ∘ i)) = D.code.symm (bits b z.2 ∘ l) then (1 : F) else 0) = _
  simp only [he, Function.comp_apply]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript

open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {d U : ℕ} {T J : Type}

structure Dispatch (D : Dictionary F d) (U : ℕ) (G : Diagram F x y)
    (T : Type) (width : J → ℕ) extends Route G T where
  place : Selector G.V J
  label : G.V → Fin d → Bool
  correct : ∀ v, D.table (label v) = G.table v
  size : ∀ v, d + G.arity v ≤ U ∧ d + G.arity v ≤ 2 ^ (width (place.write v))
  extra : (s : J) → (RAM.token (width s)).obj

namespace Dispatch
variable {D : Dictionary F d} {G : Diagram F x y} {width : J → ℕ}
  (P : Dispatch D U G T width)

def request (a : Val x) (b : Val y) (q : T → Bool) (v : G.V) : List Bool :=
  query (P.label v) (G.table v) (Sum.elim (exterior a b) q ∘ P.tap v)

def emit (a : Val x) (b : Val y) (q : T → Bool) (s : J) : (RAM.token (width s)).obj :=
  (P.place.read s).elim (P.extra s) (fun v => RAM.encodeToken _ (P.request a b q v))

def factor (s : J) : F :=
  if P.place.read s = none then RAM.tokenValue U D.eval (width s) (P.extra s) else 1

variable [Fintype J]

def scalar : F := ∏ s, P.factor s

theorem product (a : Val x) (b : Val y) (q : T → Bool) :
    (∏ s, RAM.tokenValue U D.eval (width s) (P.emit a b q s)) =
      P.scalar * ∏ v, P.toRoute.vertex a b q v := by
  have he (s : J) : RAM.tokenValue U D.eval (width s) (P.emit a b q s) =
      P.factor s * ∏ v, if s = P.place.write v then P.toRoute.vertex a b q v else 1 := by
    simp_rw [← P.place.valid]
    unfold emit factor
    cases h : P.place.read s with
    | none => simp
    | some v =>
      have hl : (P.request a b q v).length = d + G.arity v := query_length _ _ _
      have hv := P.size v
      rw [← (P.place.valid _ _).mp h] at hv
      simp only [Option.elim_some, reduceCtorEq, ite_false, one_mul, Option.some.injEq,
        Finset.prod_ite_eq, Finset.mem_univ, ite_true]
      rw [RAM.tokenValue_encode _ _ _ (hl.le.trans hv.1) (hl.le.trans hv.2)]
      exact D.eval_query _ _ (P.correct v) _
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  simp only [scalar, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

end Dispatch
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript

open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {d U : ℕ} {T J I C : Type}
  {width : J → ℕ} {D : Dictionary F d} {G : I → Diagram F x y}

namespace Dispatch

variable (S : Selector I C) (P : ∀ i, Dispatch D U (G i) T width)

def authorized (a : Val x) (b : Val y) (c : C) (t : T → Bool) : Prop :=
  ∃ i, S.read c = some i ∧ (P i).copies.Agrees (exterior a b) t

theorem sum [Fintype I] [Fintype C] [Fintype T] [Fintype J] (a : Val x) (b : Val y)
    (ok : C → (T → Bool) → Prop)
    (calls : C → (T → Bool) → (s : J) → (RAM.token (width s)).obj)
    (allowed : ∀ c t, ok c t ↔ authorized S P a b c t)
    (reads : ∀ i t, (P i).copies.Agrees (exterior a b) t →
      calls (S.write i) t = (P i).emit a b t) :
    (∑ c, ∑ t, if ok c t then ∏ s, RAM.tokenValue U D.eval (width s) (calls c t s) else 0) =
      ∑ i, (P i).scalar * (G i).eval a b := by
  rw [← S.sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases h : S.read c with
  | none =>
    have he (t) : ¬ok c t := by simp [allowed, authorized, h]
    simp [he]
  | some i =>
    have he (t) : ok c t ↔ (P i).copies.Agrees (exterior a b) t := by
      simp only [allowed, authorized, h, Option.some.injEq, exists_eq_left']
    simp only [Option.elim_some]
    rw [← (P i).toRoute.contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hx : ok c t
    · rw [ite_eq_left hx, (S.valid _ _).mp h, reads _ _ ((he _).mp hx), product]
      simp only [Route.value, ite_eq_left ((he _).mp hx)]
    · rw [ite_eq_right hx, Route.value, ite_eq_right (mt (he _).mpr hx), mul_zero]

end Dispatch
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

abbrev Actor (P V k : ℕ) := Fin P ⊕ Slot P V k

def quota {P V k : ℕ} : Actor P V k → ℕ := Sum.elim (fun _ => 1) capacity

structure Layout (x y : Wire) (P V k j H w U : ℕ) where
  hidden : Wire
  port : Actor P V k → Wire
  processor : (i : Actor P V k) → Processor (port i) (quota i) U
  read : ∀ i, slots (port i) → slots (.pair (.pair x y) hidden)
  messages : slots (tree j (Messages.row H w)) → slots (.pair (.pair x y) hidden)

variable {x y : Wire} {P V k j H w U : ℕ} {F : Type} [Field F]

namespace Layout

variable (L : Layout x y P V k j H w U) (W : List Bool → F)

def sheet : Sheet F x y j H w where
  privateBits := L.hidden
  I := Actor P V k
  port := L.port
  data i z := (L.processor i).value W (bits (L.port i) z)
  read := L.read
  messages := L.messages

theorem localChecks (i : Actor P V k) :
    ∃ n ≤ (L.processor i).cost, Wide F (8 * (U + 1)) (labels U W)
      (L.port i) .unit (fun z _ => (L.sheet W).data i z) n :=
  (L.processor i).build W _ (Equiv.refl _)

structure Fits (B C : ℕ) : Prop where
  base : 100 ≤ B
  buckets : k + 1 ≤ B
  dictionary : ceiling U + 1 ≤ B
  perimeter : wd x + wd y + wd L.hidden + 2 ^ j * w ≤ B * (V + P * C)
  inputs : ∀ i, wd (L.port i) ≤ B * (quota i + C)
  time : ∀ i, 2 ^ (L.processor i).clock ≤ B * (quota i + C)
  widths : ∀ i, 100 + (L.processor i).clock + (L.processor i).addressBits ≤ B
  gates : ∀ i, 2 ^ ((L.processor i).fanIn + 3) ≤ B

private theorem actor_sum (C : ℕ) (hC : 1 ≤ C) :
    ∑ i : Actor P V k, (quota i + C) ≤ 3 * (k + 1) * (V + P * C) := by
  rw [Fintype.sum_sum_type]
  simp only [quota, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have h₁ := sum_capacity P V k
  have h₂ := Nat.mul_le_mul_right C (Transcript.card_slots P V k)
  have h₃ : P ≤ P * C := Nat.le_mul_of_pos_right P hC
  have h₄ : P * C ≤ (k + 1) * (P * C) := Nat.le_mul_of_pos_left _ (by omega)
  linarith only [h₁, h₂, h₃, h₄, Nat.zero_le ((k + 1) * V)]

variable {B C : ℕ}

private theorem Fits.actor_bound (h : L.Fits B C) (hC : 1 ≤ C) (i : Actor P V k) :
    (L.processor i).cost ≤ 3000 * B ^ 101 * (quota i + C) := by
  let t := quota i + C
  have ht : 0 < t := by unfold t; omega
  have hB : 0 < B := lt_of_lt_of_le (by decide) h.base
  have hpow : B ≤ B ^ 100 := Nat.le_pow (by decide)
  have hp : 0 < B ^ 100 := pow_pos hB _
  have hg : 3 + 4 * (100 + (L.processor i).clock + (L.processor i).addressBits) ^ 100
      + 32 * 2 ^ ((L.processor i).fanIn + 3) ≤ 39 * B ^ 100 := by
    have h₁ := Nat.pow_le_pow_left (h.widths i) 100
    have h₂ := (h.gates i).trans hpow
    omega
  have he := Nat.mul_le_mul (h.time i) hg
  have hd : (ceiling U + 1) * quota i ≤ B * t := Nat.mul_le_mul h.dictionary (Nat.le_add_right _ _)
  have hi := h.inputs i
  change wd (L.port i) ≤ B * t at hi
  have hcost : (L.processor i).cost ≤ 9 * (B * t + B * t * (39 * B ^ 100) + 194 + 10 * (B * t)) := by
    unfold Processor.cost Program.expense
    change _ ≤ B * t * (39 * B ^ 100) at he
    rw [mul_assoc 10]
    omega
  refine hcost.trans ?_
  change _ ≤ 3000 * B ^ 101 * t
  rw [show B ^ 101 = B * B ^ 100 from pow_succ' _ _]
  generalize B ^ 100 = a at hp ⊢
  have hbt : 0 < B * t := mul_pos hB ht
  linarith only [hbt, Nat.le_mul_of_pos_right (B * t) hp]

theorem Fits.volume (h : L.Fits B C) (hC : 1 ≤ C) :
    (L.sheet W).volume (fun i => (L.processor i).cost) + 2 ^ j * w ≤ B ^ 104 * (V + P * C) := by
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Fits.actor_bound L h hC i)
  rw [← Finset.mul_sum] at ha
  have hb : (∑ i : Actor P V k, (quota i + C)) ≤ 3 * B * (V + P * C) :=
    (actor_sum C hC).trans (by gcongr; exact h.buckets)
  have hc := ha.trans (Nat.mul_le_mul_left _ hb)
  have hd : (L.sheet W).volume (fun i => (L.processor i).cost) + 2 ^ j * w ≤
      B * (V + P * C) + 3000 * B ^ 101 * (3 * B * (V + P * C)) := by
    change wd x + wd y + wd L.hidden + (∑ i, (L.processor i).cost) + 2 ^ j * w ≤ _
    have := h.perimeter
    omega
  refine hd.trans ?_
  rw [show B ^ 104 = B ^ 102 * B ^ 2 from pow_add B 102 2,
    show B * (V + P * C) + 3000 * B ^ 101 * (3 * B * (V + P * C)) = (B + 9000 * B ^ 102) * (V + P * C) by ring]
  apply Nat.mul_le_mul_right
  have h₁ : B ≤ B ^ 102 := Nat.le_pow (by decide)
  have h₂ : 10000 ≤ B ^ 2 := by nlinarith only [h.base]
  have := Nat.mul_le_mul_left (B ^ 102) h₂
  omega

end Layout
end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Layout

open Filter

theorem realizes {F : Type} [Field F] (wide : Radix.WideTag F) {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K : Type) [Field K] [Algebra F K] (x y : Wire) (P V k j H U B : ℕ)
      (L : Layout x y P V k j H (h ^ A) U) (W : List Bool → K),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → (B : ℝ) ≤ (Real.log h) ^ q → L.Fits B (h ^ (A + c)) →
      ∃ s, Wide K (8 * (U + 1)) (labels U W) x y (L.sheet W).eval s ∧
        (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  obtain ⟨A, C₀, hA, ht⟩ := Sheet.realizes wide hτ c
  refine ⟨A, C₀, hA, fun q => ?_⟩
  filter_upwards [ht (q * 104), eventually_ge_atTop 1] with h he hh
    K _ _ x y P V k j H U B L W hj hlen hH hB hf
  refine he K x y P V j H (8 * (U + 1)) (labels U W) (L.sheet W)
    (fun i => (L.processor i).cost) hj hlen hH (by omega) (L.localChecks W) ?_
  have hv := Fits.volume L W hf (one_le_pow₀ hh)
  calc
    _ ≤ (↑(B ^ 104 * (V + P * h ^ (A + c)) : ℕ) : ℝ) := Nat.cast_le.mpr hv
    _ = (B : ℝ) ^ 104 * ((V : ℝ) + P * (h : ℝ) ^ (A + c)) := by push_cast; rfl
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hB 104) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript

open scoped Classical
variable {P V k : ℕ} {R : Type} {c : Fin P → R → ℕ} {y : Records P V k R}

structure Canonical (c : Fin P → R → ℕ) (y : Records P V k R) : Prop where
  sorted : ∀ j : Fin (k + 1), Monotone (fun i => name (y ⟨j, i⟩))
  fits : ∀ s p r, y s = some (p, r) → Nat.clog 2 (c p r) = s.1.val
  occurs : ∀ p, ∃! s, ∃ r, y s = some (p, r)

theorem Canonical.records (h : Canonical c y) : ∃ x, Encodes c x y := by
  choose s hs hu using h.occurs
  choose x hx using hs
  have hh (i p r) (he : y i = some (p, r)) : i = s p ∧ r = x p := by
    have eq := hu p i ⟨r, he⟩
    rw [eq, hx] at he
    exact ⟨eq, (Prod.mk.inj (Option.some.inj he)).2.symm⟩
  have he (i p) (hi : name (y i) = p.castSucc) : i = s p := by
    cases hv : y i with
    | none => simp [hv, name, Ne.symm (Fin.castSucc_ne_last p)] at hi
    | some z =>
      obtain ⟨q, r⟩ := z
      have hpq : q = p := by simpa [hv, name] using hi
      exact hpq ▸ (hh _ _ _ hv).1
  refine ⟨x, fun j => ⟨h.sorted j, ?_, ?_⟩, ?_⟩
  · intro p
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h.fits _ _ _ (hx p)]
    constructor
    · rintro ⟨i, hi⟩
      rw [← he _ _ hi]
    · intro eq
      have e : (s p).1 = j := Fin.ext eq
      subst j
      exact ⟨(s p).2, by simp [hx, name]⟩
  · intro i i' heq hlast
    obtain ⟨p, hp⟩ := Fin.exists_castSucc_eq.mpr hlast
    have hh := (he _ p hp.symm).trans (he _ p (heq.symm.trans hp.symm)).symm
    exact eq_of_heq (Sigma.mk.inj hh).2
  · intro i
    cases hv : y i with
    | none => simp [readRecord, name]
    | some z =>
      obtain ⟨p, r⟩ := z
      simp [readRecord, name, (hh i p r hv).2]

namespace RAM.Layout
variable {a b : Wire} {j H w U : ℕ} {F : Type} [Field F]
  (L : Layout a b P V k j H w U) (W : List Bool → F)

def entry (x : Val a) (y : Val b) (z : Val L.hidden) : F :=
  if Messages.valid j H w (Install.project L.messages ((x, y), z))
  then ∏ i, (L.sheet W).data i (Install.project (L.read i) ((x, y), z)) else 0

theorem eval_records [Fintype R] (x : Val a) (y : Val b)
    (c : Fin P → R → ℕ) (good : (Fin P → R) → Prop) (value : (Fin P → R) → F)
    (read : Val L.hidden → Records P V k R) (write : Records P V k R → Val L.hidden)
    (bounds : ∀ z, good z → (∀ p, 0 < c p (z p) ∧ c p (z p) ≤ 2 ^ k) ∧ ∑ p, c p (z p) ≤ V)
    (live : ∀ b, L.entry W x y b ≠ 0 → Canonical c (read b) ∧ write (read b) = b ∧
      ∀ z, Encodes c z (read b) → good z)
    (accept : ∀ z s, good z → Encodes c z s → read (write s) = s ∧ L.entry W x y (write s) = value z) :
    (L.sheet W).eval x y = ∑ z, if good z then value z else 0 := by
  let f := L.entry W x y
  let g := fun s => ∑ b, if read b = s then f b else 0
  have hg : (L.sheet W).eval x y = ∑ s, g s := by
    change ∑ b, f b = _
    unfold g
    rw [Finset.sum_comm]
    simp
  rw [hg]
  apply encode_sum c good value g bounds
  · intro z s hz hs
    obtain ⟨h₁, h₂⟩ := accept z s hz hs
    unfold g
    rw [Finset.sum_eq_single (write s)]
    · simpa [h₁] using h₂
    · intro b _ hb
      split
      · rename_i he
        by_contra! hh
        exact hb ((live b hh).2.1.symm.trans (congrArg write he))
      · rfl
    · simp
  · intro s hs
    apply Finset.sum_eq_zero
    intro b _
    split
    · rename_i he
      by_contra! hb
      obtain ⟨hc, _, hv⟩ := live b hb
      obtain ⟨z, hz⟩ := hc.records
      exact hs ⟨z, hv z hz, he ▸ hz⟩
    · rfl

end RAM.Layout
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Layout

open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {P V k j H w U : ℕ}
  (L : Layout x y P V k j H w U)

abbrev Seat (P V k U : ℕ) := Σ i : Actor P V k, Calls (quota i) U

def depth (s : Seat P V k U) := s.2.1.val

def signals (a : Val x) (b : Val y) (z : Val L.hidden) (i : Actor P V k) :=
  (L.processor i).program.eval (bits (L.port i) (Install.project (L.read i) ((a, b), z)))

def ok (a : Val x) (b : Val y) (z : Val L.hidden) : Prop :=
  Messages.valid j H w (Install.project L.messages ((a, b), z)) ∧
    ∀ i, L.signals a b z i (L.processor i).accept = true

def calls (a : Val x) (b : Val y) (z : Val L.hidden) (s : Seat P V k U) :
    (token (depth s)).obj :=
  (token (depth s)).code.symm (L.signals a b z s.1 ∘ (L.processor s.1).call s.2)

theorem entry_eq (W : List Bool → F) (a : Val x) (b : Val y) (z : Val L.hidden) :
    L.entry W a b z =
      if L.ok a b z then ∏ s, tokenValue U W (depth s) (L.calls a b z s) else 0 := by
  unfold entry ok
  by_cases hm : Messages.valid j H w (Install.project L.messages ((a, b), z))
  swap
  · simp only [hm, false_and, ite_false]
  simp only [hm, true_and, ite_true]
  have hd (i : Actor P V k) :
      (L.sheet W).data i (Install.project (L.read i) ((a, b), z)) =
        if L.signals a b z i (L.processor i).accept then
          ∏ s, tokenValue U W (depth ⟨i, s⟩) (L.calls a b z ⟨i, s⟩) else 0 := rfl
  by_cases hp : ∀ i, L.signals a b z i (L.processor i).accept = true
  · rw [ite_eq_left hp, Fintype.prod_sigma]
    exact Finset.prod_congr rfl (fun i _ => (hd i).trans (ite_eq_left (hp i)))
  · rw [ite_eq_right hp]
    obtain ⟨i, hi⟩ := not_forall.mp hp
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hd i).trans (ite_eq_right hi))

variable {d : ℕ} {I C T : Type} (D : Dictionary F d) (G : I → Diagram F x y)

structure Implements where
  choice : Selector I C
  store : C × (T → Bool) ≃ Val L.hidden
  dispatch : ∀ i, Dispatch D U (G i) T (depth (P := P) (V := V) (k := k) (U := U))
  allowed : ∀ a b c t, L.ok a b (store (c, t)) ↔ Dispatch.authorized choice dispatch a b c t
  emits : ∀ a b i t, (dispatch i).copies.Agrees (exterior a b) t →
    L.calls a b (store (choice.write i, t)) = (dispatch i).emit a b t

theorem Implements.eval [Fintype I] [Fintype C] [Fintype T] (H : L.Implements D G (C := C) (T := T))
    (a : Val x) (b : Val y) :
    (L.sheet D.eval).eval a b = ∑ i, (H.dispatch i).scalar * (G i).eval a b := by
  change (∑ z, L.entry D.eval a b z) = _
  rw [← Equiv.sum_comp H.store, Fintype.sum_prod_type]
  simp_rw [entry_eq]
  exact Dispatch.sum H.choice H.dispatch a b _ _ (H.allowed a b) (H.emits a b)

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript.RAM

open Filter
open scoped Classical

theorem labeled {K : Type} [Field K] {a b : Wire} {f : Val a → Val b → K}
    {W : List Bool → K} {U s : ℕ} (h : Wide K (8 * (U + 1)) (labels U W) a b f s) :
    Labeled f (ceiling U + 1) s (8 * (U + 1)) := by
  let L := (Finset.range (ceiling U + 1)).image (label U W)
  have he : (↑L : Set (Table K)) = labels U W := by
    ext
    simp [L, labels]
  exact ⟨L, Finset.card_image_le.trans_eq (Finset.card_range _), he.symm ▸ h⟩

theorem Layout.realizes_routes {F : Type} [Field F] (wide : Radix.WideTag F)
    {τ : ℝ} (hτ : 0 < τ) (c : ℕ) :
    ∃ A C₀ : ℕ, 1 < A ∧ ∀ q : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ (K I C T : Type) [Field K] [Algebra F K] [Fintype I] [Fintype C] [Fintype T]
      (x y : Wire) (P V k j H U B d : ℕ) (L : Layout x y P V k j H (h ^ A) U)
      (D : Dictionary K d) (G : I → Diagram K x y) (E : L.Implements D G (C := C) (T := T)),
      1 ≤ j → j ≤ h ^ 2 → H ≤ h ^ 2 → (B : ℝ) ≤ (Real.log h) ^ q → L.Fits B (h ^ (A + c)) →
      ∃ s, Labeled (fun a b => ∑ i, (E.dispatch i).scalar * (G i).eval a b)
        (ceiling U + 1) s (8 * (U + 1)) ∧ (s : ℝ) ≤ (h : ℝ) ^ τ * V + P * (h : ℝ) ^ C₀ := by
  obtain ⟨A, C, hA, ht⟩ := Layout.realizes wide hτ c
  refine ⟨A, C, hA, fun q => ?_⟩
  filter_upwards [ht q] with h he K I C T _ _ _ _ _ x y P V k j H U B d L D G E hj hj' hH hB hfit
  obtain ⟨s, hs, hcost⟩ := he K x y P V k j H U B L D.eval hj hj' hH hB hfit
  refine ⟨s, ?_, hcost⟩
  have hv : (L.sheet D.eval).eval = fun a b => ∑ i, (E.dispatch i).scalar * (G i).eval a b :=
    funext fun a => funext fun b => Layout.Implements.eval L D G E a b
  exact hv ▸ labeled hs

end OAI.LinearAlgebra.MatrixExponent.Transcript.RAM
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

variable {F : Type*} [Field F] {a b c s : ℝ}

@[simp] theorem side_one (n : ℕ) : side n 1 = n := by simp [side]

theorem square (F : Type*) [Field F] : exponent F 1 1 1 = MatrixExponent.omega F := by
  unfold exponent MatrixExponent.omega Admissible MatrixExponent.Admissible
  simp only [side_one]
  rfl

theorem side_pos {n : ℕ} (hn : 0 < n) (a : ℝ) : 0 < side n a :=
  Nat.ceil_pos.mpr (by positivity)

theorem side_le {n : ℕ} (hn : 0 < n) (ha : 0 ≤ a) :
    (side n a : ℝ) ≤ 2 * (n : ℝ) ^ a := by
  have h : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hn) ha
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)

private theorem naive (F : Type*) [Field F] (i j k : ℕ) :
    ∃ m : ℕ, Computes F i j k m ∧ m ≤ i * j * (k * 2) := by
  have h (p : Pos i j) :
      CanMake (initial F i j k) (Fintype.card (Fin k) * 2) {output F p} :=
    CanMake.linear (Or.inl ⟨0, map_zero _⟩) (fun _ => Or.inr ⟨_, rfl⟩)
      (fun _ => Or.inr ⟨_, rfl⟩)
  obtain ⟨m, hm, T, hT, ho⟩ := CanMake.range h
  exact ⟨m, ⟨T, hT.embed, fun p => ho ⟨p, rfl⟩⟩, by simpa [Pos] using hm⟩

theorem volume_admissible (F : Type*) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Admissible F a b c (a + b + c) := by
  intro ε hε
  refine ⟨16, by norm_num, ?_⟩
  intro n hn
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨m, hm, hcost⟩ := naive F (side n a) (side n b) (side n c)
  refine ⟨m, hm, ?_⟩
  calc
    (m : ℝ) ≤ (side n a : ℝ) * side n b * (side n c * 2) := by exact_mod_cast hcost
    _ ≤ (2 * (n : ℝ) ^ a) * (2 * (n : ℝ) ^ b) * (2 * (n : ℝ) ^ c * 2) := by
      gcongr <;> apply side_le <;> assumption
    _ = 16 * (n : ℝ) ^ (a + b + c) := by rw [Real.rpow_add hn₀, Real.rpow_add hn₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)) (by norm_num)

theorem le_admissible_of_cost (hs : Admissible F a b c s) {t : ℝ}
    (hl : ∀ n m : ℕ, 2 ≤ n → Computes F (side n a) (side n b) (side n c) m →
      (n : ℝ) ^ t ≤ 2 * m) : t ≤ s := by
  by_contra! hlt
  let ε := (t - s) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, _, hC⟩ := hs ε hε
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop (2 * C))).exists
  obtain ⟨m, hm, hcost⟩ := hC n (by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (hl n m hn hm).not_gt
  calc
    2 * (m : ℝ) ≤ (2 * C) * (n : ℝ) ^ (s + ε) := by linarith
    _ < (n : ℝ) ^ ε * (n : ℝ) ^ (s + ε) := mul_lt_mul_of_pos_right hp (by positivity)
    _ = (n : ℝ) ^ t := by rw [← Real.rpow_add hn₀, show ε + (s + ε) = t by dsimp [ε]; ring]

private theorem area_cost {n m : ℕ} (hn : 0 < n)
    (h : side n a * side n b ≤ 2 * m) : (n : ℝ) ^ (a + b) ≤ 2 * m := by
  rw [Real.rpow_add (by positivity)]
  calc
    _ ≤ (side n a : ℝ) * side n b :=
      mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast h

theorem areas_le_admissible (h : Admissible F a b c s) :
    max (a + b) (max (a + c) (b + c)) ≤ s := by
  refine max_le ?_ (max_le ?_ ?_) <;> apply le_admissible_of_cost h <;> intro n m hn hm
  · exact area_cost (by omega) ((bilinearize hm).area (side_pos (by omega) c))
  · rw [add_comm a c]
    exact area_cost (by omega) ((bilinearize hm).cycle.cycle.area (side_pos (by omega) b))
  · exact area_cost (by omega) ((bilinearize hm).cycle.area (side_pos (by omega) a))

theorem bounds (F : Type*) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max (a + b) (max (a + c) (b + c)) ≤ exponent F a b c ∧
      exponent F a b c ≤ a + b + c := by
  have h := volume_admissible F ha hb hc
  exact ⟨le_csInf ⟨_, h⟩ (fun _ ht => areas_le_admissible ht),
    csInf_le ⟨_, fun _ ht => areas_le_admissible ht⟩ h⟩

theorem coordinate_plane (F : Type*) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a = 0 ∨ b = 0 ∨ c = 0) : exponent F a b c = a + b + c := by
  obtain ⟨hl, hu⟩ := bounds F ha hb hc
  refine le_antisymm hu ?_
  rw [max_le_iff, max_le_iff] at hl
  rcases h with h | h | h <;> linarith [hl.1, hl.2.1, hl.2.2]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section
namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Foundation

namespace Arithmetic

inductive Gate (Input Register : Type*) where
  | constant : ℂ → Gate Input Register
  | input : Input → Gate Input Register
  | add : Register → Register → Gate Input Register
  | sub : Register → Register → Gate Input Register
  | mul : Register → Register → Gate Input Register

namespace Gate

variable {Input Register : Type*}

def eval (inputs : Input → ℂ) (registers : Register → ℂ) : Gate Input Register → ℂ
  | .constant z => z
  | .input i => inputs i
  | .add i j => registers i + registers j
  | .sub i j => registers i - registers j
  | .mul i j => registers i * registers j

def cost : Gate Input Register → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ _ => 1

end Gate

inductive Program (Input : Type*) : ℕ → Type _ where
  | nil : Program Input 0
  | step {r : ℕ} : Program Input r → Gate Input (Fin r) → Program Input (r + 1)

namespace Program

variable {Input : Type*}

def eval : {r : ℕ} → Program Input r → (Input → ℂ) → Fin r → ℂ
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .step p g, inputs =>
    Fin.cases (g.eval inputs (p.eval inputs)) (p.eval inputs)

def cost : {r : ℕ} → Program Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .step p g => p.cost + g.cost

@[simp] theorem eval_step_zero {r : ℕ} (p : Program Input r)
    (g : Gate Input (Fin r)) (inputs : Input → ℂ) :
    (p.step g).eval inputs 0 = g.eval inputs (p.eval inputs) := rfl

@[simp] theorem eval_step_succ {r : ℕ} (p : Program Input r)
    (g : Gate Input (Fin r)) (inputs : Input → ℂ) (i : Fin r) :
    (p.step g).eval inputs i.succ = p.eval inputs i := rfl

@[simp] theorem cost_step {r : ℕ} (p : Program Input r)
    (g : Gate Input (Fin r)) : (p.step g).cost = p.cost + g.cost := rfl

end Program

abbrev MatrixInput (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

def matrixInputs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : MatrixInput n → ℂ
  | .inl (i, j) => A i j
  | .inr (j, k) => B j k

structure MatrixAlgorithm (n : ℕ) where
  registers : ℕ
  program : Program (MatrixInput n) registers
  output : Fin n → Fin n → Fin registers

namespace MatrixAlgorithm

def eval {n : ℕ} (P : MatrixAlgorithm n)
    (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => P.program.eval (matrixInputs A B) (P.output i k)

def Correct {n : ℕ} (P : MatrixAlgorithm n) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℂ, P.eval A B = A * B

def cost {n : ℕ} (P : MatrixAlgorithm n) : ℕ := P.program.cost

theorem correct_iff_entries {n : ℕ} (P : MatrixAlgorithm n) :
    P.Correct ↔ ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n),
      P.program.eval (matrixInputs A B) (P.output i k) = ∑ j, A i j * B j k := by
  constructor
  · intro h A B i k
    exact congrFun (congrFun (h A B) i) k
  · intro h A B
    funext i k
    exact h A B i k

end MatrixAlgorithm

def scalarAlgorithm : MatrixAlgorithm 1 where
  registers := 3
  program := ((Program.nil.step (.input (.inl (0, 0)))).step
    (.input (.inr (0, 0)))).step (.mul 1 0)
  output := fun _ _ => 0

theorem scalarAlgorithm_correct : scalarAlgorithm.Correct := by
  intro A B
  funext i k
  have hi : i = 0 := Subsingleton.elim _ _
  have hk : k = 0 := Subsingleton.elim _ _
  subst i
  subst k
  change A 0 0 * B 0 0 = (A * B) 0 0
  simp [Matrix.mul_apply]

@[simp] theorem scalarAlgorithm_cost : scalarAlgorithm.cost = 1 := rfl

def AdmissibleExponent (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∃ P : MatrixAlgorithm n,
      P.Correct ∧ (P.cost : ℝ) ≤ C * (n : ℝ) ^ (τ + ε)

noncomputable def omega : ℝ := sInf {τ : ℝ | AdmissibleExponent τ}

end Arithmetic

namespace Tensor

def matrixMultiplication (a b c : ℕ) :
    Tensor ℂ (Fin a × Fin b) (Fin b × Fin c) (Fin c × Fin a) :=
  fun x y z => if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

@[simp] theorem matrixMultiplication_matching (a b c : ℕ)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    matrixMultiplication a b c (i, j) (j, k) (k, i) = 1 := by
  simp [matrixMultiplication]

end Tensor
end MatrixMultiplication.Foundation

end

end OAI
end
