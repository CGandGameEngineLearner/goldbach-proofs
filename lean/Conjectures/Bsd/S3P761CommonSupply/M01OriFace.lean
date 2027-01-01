import Conjectures.Bsd.ClosureExportRadcomC06StageSig

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Face.lean. -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.OriFace

open Equiv (Perm swap)
open Conjectures.Bsd.SeedEcTower (Color color)
open Conjectures.Bsd.C06StageSig (Face Shape)

section
variable (e f : Face)

lemma shape_src : e.shape.src = color e.a := rfl
lemma shape_tgt : e.shape.tgt = color e.b := rfl
lemma rv_a : e.rv.a = e.b := rfl
lemma rv_b : e.rv.b = e.a := rfl
lemma rv_rv : e.rv.rv = e := by cases e; rfl

lemma mem_supp (i : ℕ) : i ∈ e.supp ↔ i = e.a ∨ i = e.b := by
  simp [Face.supp]

lemma a_mem : e.a ∈ e.supp := (mem_supp e _).mpr (.inl rfl)
lemma b_mem : e.b ∈ e.supp := (mem_supp e _).mpr (.inr rfl)

lemma card_supp : e.supp.card = 2 := by
  simp [Face.supp, e.ne]

lemma supp_rv : e.rv.supp = e.supp := by
  ext i
  simp [mem_supp, Face.rv, or_comm]

lemma diag_rv (x y : ℝ) : e.rv.diag x y = e.diag y x := by
  simp [Face.diag, Face.rv, add_comm]

lemma ne_of_disjoint {e f : Face} (d : Disjoint e.supp f.supp) : e ≠ f := by
  rintro rfl
  exact Finset.disjoint_left.mp d (a_mem e) (a_mem e)

lemma disjoint_left {s : Finset ℕ} : Disjoint e.supp s ↔ e.a ∉ s ∧ e.b ∉ s := by
  simp [Face.supp]

lemma disjoint_right {s : Finset ℕ} : Disjoint s e.supp ↔ e.a ∉ s ∧ e.b ∉ s :=
  disjoint_comm.trans (disjoint_left e)

lemma exists_axis (c : Color) (s : Finset ℕ) : ∃ i, color i = c ∧ i ∉ s := by
  cases c with
  | E =>
    let n := s.sup id + 1
    refine ⟨2 * n, ?_, ?_⟩
    · simp [color]
    · intro hmem
      have hle : 2 * n ≤ s.sup id := Finset.le_sup (f := id) hmem
      omega
  | M =>
    let n := s.sup id + 1
    refine ⟨2 * n + 1, ?_, ?_⟩
    · simp [color]
    · intro hmem
      have hle : 2 * n + 1 ≤ s.sup id := Finset.le_sup (f := id) hmem
      omega

lemma fresh (s : Finset ℕ) (g : Shape) :
    ∃ e : Face, e.shape = g ∧ Disjoint e.supp s := by
  obtain ⟨i, hi, ni⟩ := exists_axis g.src s
  obtain ⟨j, hj, nj⟩ := exists_axis g.tgt (insert i s)
  simp only [Finset.mem_insert, not_or] at nj
  refine ⟨⟨i, j, Ne.symm nj.1⟩, ?_, (disjoint_left _).mpr ⟨ni, nj.2⟩⟩
  cases g
  simp only [Face.shape] at hi hj ⊢
  congr

/-- Canonical permutation between faces, moving as few axes as possible. -/
def perm : Perm ℕ :=
  (swap e.a f.a).trans (swap ((swap e.a f.a) e.b) f.b)

lemma perm_b : perm e f e.b = f.b :=
  Equiv.swap_apply_left _ _

lemma perm_a : perm e f e.a = f.a := by
  refine Eq.trans (Equiv.swap_apply_of_ne_of_ne ?_ ?_) (Equiv.swap_apply_left ..)
  · exact (swap e.a f.a).injective.ne e.ne
  · simp [f.ne]

lemma maps_perm : e.Maps f (perm e f) :=
  ⟨perm_a e f, perm_b e f⟩

lemma perm_self : perm e e = Equiv.refl _ := by
  simp [perm]

variable {e f}

lemma perm_outside {i : ℕ} (hi : i ∉ e.supp) (hi' : i ∉ f.supp) : perm e f i = i := by
  simp only [mem_supp, not_or] at hi hi'
  have h := Equiv.swap_apply_of_ne_of_ne hi.1 hi'.1
  exact Eq.trans (Equiv.swap_apply_of_ne_of_ne ((swap e.a f.a).injective.ne hi.2)
    (h.symm ▸ hi'.2)) h

private lemma color_swap {a b : ℕ} (h : color a = color b) (i : ℕ) :
    color (swap a b i) = color i := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all

lemma color_perm (h : e.shape = f.shape) (i : ℕ) : color (perm e f i) = color i :=
  let h₁ : color e.a = color f.a := congrArg Shape.src h
  let h₂ : color e.b = color f.b := congrArg Shape.tgt h
  (color_swap ((color_swap h₁ _).trans h₂) _).trans (color_swap h₁ i)

lemma maps_on {σ : ℕ → ℕ} (h : e.Maps f σ) {i : ℕ} (hi : i ∈ e.supp) : σ i ∈ f.supp := by
  rcases (mem_supp e i).mp hi with rfl | rfl <;> simp [h.a, h.b, a_mem, b_mem]

lemma maps_mapsTo {σ : ℕ → ℕ} (h : e.Maps f σ) : Set.MapsTo σ e.supp f.supp :=
  fun _ => maps_on h

lemma maps_bijOn {σ : ℕ → ℕ} (h : e.Maps f σ) : Set.BijOn σ e.supp f.supp := by
  refine ⟨maps_mapsTo h, ?_, ?_⟩
  · intro i hi j hj
    rcases (mem_supp e i).mp hi with rfl | rfl <;>
      rcases (mem_supp e j).mp hj with rfl | rfl <;> simp [h.a, h.b, f.ne, f.ne.symm]
  · intro i hi
    rcases (mem_supp f i).mp hi with rfl | rfl
    · exact ⟨e.a, a_mem e, h.a⟩
    · exact ⟨e.b, b_mem e, h.b⟩

lemma maps_shape {σ : ℕ → ℕ} (h : e.Maps f σ) (hc : ∀ i, color (σ i) = color i) :
    e.shape = f.shape := by
  have h1 : color e.a = color f.a := (hc e.a).symm.trans (congrArg color h.a)
  have h2 : color e.b = color f.b := (hc e.b).symm.trans (congrArg color h.b)
  simp [Face.shape, h1, h2]

lemma maps_eqOn {σ τ : ℕ → ℕ} (h : e.Maps f σ) (h' : e.Maps f τ) : Set.EqOn σ τ e.supp := by
  intro i hi
  rcases (mem_supp e i).mp hi with rfl | rfl <;> simp [h.a, h.b, h'.a, h'.b]

lemma maps_self : e.Maps e id := ⟨rfl, rfl⟩

lemma maps_trans {g : Face} {σ τ : ℕ → ℕ} (h : e.Maps f σ) (h' : f.Maps g τ) :
    e.Maps g (τ ∘ σ) :=
  ⟨(congrArg τ h.a).trans h'.a, (congrArg τ h.b).trans h'.b⟩

lemma maps_symm {σ : Perm ℕ} (h : e.Maps f σ) : f.Maps e σ.symm :=
  ⟨by rw [← h.a, σ.symm_apply_apply], by rw [← h.b, σ.symm_apply_apply]⟩

lemma maps_rv {σ : ℕ → ℕ} (h : e.Maps f σ) : e.rv.Maps f.rv σ := ⟨h.b, h.a⟩

lemma maps_perm_outside {g : Face} (de : Disjoint e.supp g.supp)
    (df : Disjoint f.supp g.supp) : g.Maps g (perm e f) :=
  let h {i} (hi : i ∈ g.supp) : perm e f i = i :=
    perm_outside (Finset.disjoint_left.mp de.symm hi)
      (Finset.disjoint_left.mp df.symm hi)
  ⟨h (a_mem g), h (b_mem g)⟩

end
end Conjectures.Bsd.S3P761CommonSupplyAux.OriFace
