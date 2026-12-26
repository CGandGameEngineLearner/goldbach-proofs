import Mathlib
import Conjectures.Bsd.ClosureShaOpsConcretePriceV2

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsConcretePriceV2

private theorem gridConflict [TapeTheory] [FlagTheory.{1}] [PriceTheoryConcrete]
    {D : Script} {p : Nat.Primes} (hp : Unram D.K p) (S : ModelFixed D) : False := by
  let g : Levels := ⟨1, fun i => (i.val : ℝ) * 2, by
    intro i j h
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (show i.val < j.val from h)) (by norm_num)⟩
  let z : FoldedSqFixed.State S.toFoldedSqFixed := 0
  let y := shift z 1
  have h0 : g.val 0 = 0 := by norm_num [g]
  have h2 : g.val (Fin.last g.n) = 2 := by norm_num [g, Fin.last]
  have hz : g.Supports z := by
    intro t
    by_cases h : t ≤ 0
    · exact ⟨0, by rw [h0]; simp [z, cut_zero, h]⟩
    · exact ⟨Fin.last g.n, by rw [h2]; norm_num [z, cut_zero, h]⟩
  have hy : g.Supports y := by
    intro t
    by_cases h : t - 1 ≤ 0
    · exact ⟨0, by rw [h0]; norm_num [y, z, cut_shift, cut_zero, h]⟩
    · exact ⟨Fin.last g.n, by rw [h2]; norm_num [y, z, cut_shift, cut_zero, h]⟩
  have hs : levelsSample g y = levelsSample g z := by
    funext i
    have hi : i.succ = Fin.last g.n := by
      apply Fin.ext
      change i.val + 1 = 1
      have hi : i.val < 1 := i.isLt
      omega
    unfold levelsSample
    rw [hi, h2]
    norm_num [y, z, cut_shift, cut_zero]
  have he : ModelFixedConcrete.concretePrice S hp (fun _ => y) =
      ModelFixedConcrete.concretePrice S hp (fun _ => z) := by
    rw [ModelFixedConcrete.concretePrice_grid S hp (g := g) (fun _ => hy),
        ModelFixedConcrete.concretePrice_grid S hp (g := g) (fun _ => hz)]
    unfold gridPrice charges
    simp only [hs]
  have law := ModelFixedConcrete.concretePrice_law S hp
  have hc := law.cash 0 (fun _ => 1)
  simp only [mul_one, law.zero, sum_VPlaceWeight] at hc
  have eq : y = z := hc.symm.trans (he.trans law.zero)
  have ce := congrArg (fun x : FoldedSqFixed.State S.toFoldedSqFixed => cut x 1) eq
  change cut (shift (0 : FoldedSqFixed.State S.toFoldedSqFixed) 1) 1 =
    cut (0 : FoldedSqFixed.State S.toFoldedSqFixed) 1 at ce
  rw [cut_shift, cut_zero, cut_zero] at ce
  norm_num at ce
  have ht := S.toFoldedSqFixed.total_cut
  unfold total at ht
  rw [ce, len_bot] at ht
  exact zero_ne_one ht

theorem Conjectures.Bsd.ShaOpsP647AccessVConcrete : (Conjectures.Bsd.ShaOpsConcretePriceV2.BlockAccessVConcrete) := by
  intro hTape hFlag hPrice
  refine ⟨fun {u} a _kit => ?_⟩
  refine ⟨{
    bill := fun _ _ => 0
    isFee := fun _ => ⟨continuous_const, monotone_const, concaveOn_const 0 convex_univ, le_rfl⟩
    congr := fun _ => rfl
    opening := fun _ _ _ => zero_le_one
  }, ?_⟩
  intro S _ _ _ _
  letI : NumberField a.K := a.nf
  letI : IsGalois ℚ a.K := a.gal
  exact (gridConflict (D := a.script) (p := a.arena.p) a.arena.unram S).elim
