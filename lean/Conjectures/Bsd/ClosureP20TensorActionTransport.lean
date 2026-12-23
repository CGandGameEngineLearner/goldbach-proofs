import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext9

open Conjectures.Bsd.SeedC03.Sheet

theorem Conjectures.Bsd.ClosureP20TensorActionTransport : (∀ (C D : Conjectures.Bsd.SeedC03.Sheet) [C.Tensor] [D.Tensor] (F : C.Map D) [F.Total] [F.Sym] [F.StrictMul] (B : C.Ob) (ρ : (n : ℕ) → Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire n) → C.Arr),
  (∀ (n : ℕ) (g : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire n)), (ρ n g).On (B ^ n) (B ^ n) ∧ (ρ n g).Iso) →
  (∀ n : ℕ, ρ n (Equiv.refl (Conjectures.Bsd.SeedC02.BookData.Wire n)) = (B ^ n).id) →
  (∀ (n : ℕ) (g f : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire n)), ρ n (g.trans f) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (ρ n f) (ρ n g)) →
  (∀ (n m k : ℕ) (h : n + m = k) (g : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire n)) (f : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire m)), ρ k (Conjectures.Bsd.SeedC02.BookData.Wire.par h g f) = ρ n g * ρ m f) →
  (∀ (n m k : ℕ) (h : n + m = k) (h' : m + n = k), ρ k (Conjectures.Bsd.SeedC02.BookData.Wire.swap h h') = (B ^ n).swap (B ^ m)) →
  (∀ (n : ℕ) (g : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire n)), (F.arr (ρ n g)).On ((F.ob B) ^ n) ((F.ob B) ^ n) ∧ (F.arr (ρ n g)).Iso) ∧
  (∀ n : ℕ, F.arr (ρ n (Equiv.refl (Conjectures.Bsd.SeedC02.BookData.Wire n))) = ((F.ob B) ^ n).id) ∧
  (∀ (n : ℕ) (g f : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire n)), F.arr (ρ n (g.trans f)) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (F.arr (ρ n f)) (F.arr (ρ n g))) ∧
  (∀ (n m k : ℕ) (h : n + m = k) (g : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire n)) (f : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire m)), F.arr (ρ k (Conjectures.Bsd.SeedC02.BookData.Wire.par h g f)) = F.arr (ρ n g) * F.arr (ρ m f)) ∧
  (∀ (n m k : ℕ) (h : n + m = k) (h' : m + n = k), F.arr (ρ k (Conjectures.Bsd.SeedC02.BookData.Wire.swap h h')) = ((F.ob B) ^ n).swap ((F.ob B) ^ m))) := by
  intro C D tc td F tot symmF strictF B ρ hon hid hcomp hpar hswap
  have dom := tot.all
  have one : F.ob 1 = 1 := by
    have e : F.unit.src = F.ob 1 := symmF.unit_on.src
    rw [strictF.unit_one, ← td.id_one, Ob.src_id] at e
    exact e.symm
  have mul (X Y : C.Ob) : F.ob (X * Y) = F.ob X * F.ob Y := by
    have e : (F.split X Y).src = F.ob (X * Y) := (symmF.split_on X Y).src
    rw [strictF.split_id X Y (dom _) (dom _), Ob.src_id] at e
    exact e.symm
  have powB (n : ℕ) : F.ob (B ^ n) = F.ob B ^ n := by
    induction n with
    | zero => simpa only [pow_zero] using one
    | succ n ih => rw [pow_succ, mul, ih, pow_succ]
  have onB (n) (g) : (F.arr (ρ n g)).On (F.ob B ^ n) (F.ob B ^ n) :=
    ⟨by rw [F.src_arr, (hon n g).1.src, powB],
     by rw [F.tgt_arr, (hon n g).1.tgt, powB]⟩
  have idB (n) : F.arr (ρ n (Equiv.refl _)) = (F.ob B ^ n).id := by
    rw [hid, F.arr_id' _ (dom _), powB]
  have compB (n : ℕ) (g f : Equiv.Perm (Conjectures.Bsd.SeedC02.BookData.Wire n)) :
      F.arr (ρ n (g.trans f)) = Arr.comp (F.arr (ρ n f)) (F.arr (ρ n g)) := by
    rw [hcomp]
    exact F.arr_comp' _ _ ((hon n g).1.tgt.trans (hon n f).1.src.symm)
      (dom _) (dom _) (dom _)
  refine ⟨?_, idB, compB, ?_, ?_⟩
  · intro n g
    refine ⟨onB n g, ?_, ?_⟩
    · apply Arr.mono_of_left_inv (g := F.arr (ρ n g.symm))
      rw [← compB, Equiv.self_trans_symm, idB, (onB n g).src]
    · apply Arr.epi_of_right_inv (g := F.arr (ρ n g.symm))
      rw [← compB, Equiv.symm_trans_self, idB, (onB n g).tgt]
  · intro n m k h g f
    rw [hpar n m k h]
    suffices ∀ a b : C.Arr, F.arr (a * b) = F.arr a * F.arr b from this _ _
    intro a b
    have e : Arr.comp (F.arr a * F.arr b) (F.split a.src b.src) =
        Arr.comp (F.split a.tgt b.tgt) (F.arr (a * b)) :=
      symmF.natural a b (dom _) (dom _) (dom _) (dom _)
    have hs : (F.arr a * F.arr b).src = F.ob a.src * F.ob b.src := by
      rw [td.src_mul, F.src_arr, F.src_arr]
    have ht : (F.arr (a * b)).tgt = F.ob a.tgt * F.ob b.tgt := by
      rw [F.tgt_arr, tc.tgt_mul, mul]
    rw [strictF.split_id _ _ (dom _) (dom _), strictF.split_id _ _ (dom _) (dom _),
      Arr.comp_id hs, Arr.id_comp ht] at e
    exact e.symm
  · intro n m k h h'
    rw [hswap n m k h h', ← powB, ← powB]
    suffices ∀ X Y : C.Ob, F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) from this _ _
    intro X Y
    have e : Arr.comp ((F.ob X).swap (F.ob Y)) (F.split X Y) =
        Arr.comp (F.split Y X) (F.arr (X.swap Y)) :=
      symmF.swap X Y (dom _) (dom _)
    have ht : (F.arr (X.swap Y)).tgt = F.ob Y * F.ob X := by
      rw [F.tgt_arr, show (X.swap Y).tgt = Y * X from (tc.braid_on X Y).tgt, mul]
    have hs : ((F.ob X).swap (F.ob Y)).src = F.ob X * F.ob Y :=
      (td.braid_on _ _).src
    rw [strictF.split_id _ _ (dom _) (dom _), strictF.split_id _ _ (dom _) (dom _),
      Arr.comp_id hs, Arr.id_comp ht] at e
    exact e.symm
