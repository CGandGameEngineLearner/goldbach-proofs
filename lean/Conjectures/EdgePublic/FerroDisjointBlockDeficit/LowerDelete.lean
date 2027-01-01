import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerRatio

noncomputable section
namespace FTOD.EndWindow.Last
open Finset Equiv Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {q N : ℕ} {C : ℝ}
variable (P : Expansion B G q C N)

def obs (t : ℝ) (I : Finset ↥G) (F : Perm (X l) → ℝ) (x : State l G) :=
  F x.1 * factor P t I x

def moment (t : ℝ) (R : Finset (Patch.Bonds l)) (I : Finset ↥G) (F : Perm (X l) → ℝ) :=
  evolve (advance P) R t (obs P t I F) (fresh G)

theorem inside_moment {t : ℝ} (ht : 0 < t) {I : Finset ↥G} {j : ↥G} (hj : j ∉ I)
    (F : Perm (X l) → ℝ) (x : State l G) (hx : x.2 j = some 1) :
    evolve (advance P) (P.inside j) t (obs P t (insert j I) F) x =
      obs P t I (insertOne P j F) x := by
  let R (z : State l G) (y : Perm (X l)) : Prop :=
    z.1 = x.1 * y ∧ z.2 j = some y ∧ ∀ k ∈ I, z.2 k = x.2 k
  let H (y : Perm (X l)) := F (x.1 * y) * factor P t I x
  have he (z : State l G) (y : Perm (X l)) (h : R z y) :
      obs P t (insert j I) F z = H y * ratio P t j y := by
    have h1 : pay P t j z = ratio P t j y := by simp only [pay, h.2.1]
    have h2 : factor P t I z = factor P t I x := by
      refine prod_congr rfl fun k hk => ?_
      simp only [pay, h.2.2 k hk]
    have h3 : factor P t (insert j I) z = pay P t j z * factor P t I z :=
      prod_insert hj
    dsimp only [obs, H]
    rw [h.1, h3, h1, h2]
    ring
  have hd (i : ↥(P.inside j)) (z : State l G) (y : Perm (X l)) (h : R z y) :
      R (advance P i.val z) (y * letters P j i) := by
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · change z.1 * tau l i.val = x.1 * (y * tau l i.val)
      rw [h.1, mul_assoc]
    · rw [advance_in P j i.property, h.2.1]
      rfl
    · have hne : j ≠ k := fun e => hj (e ▸ hk)
      rw [advance_other P j k hne i.property, h.2.2 k hk]
  have h0 : R x 1 := ⟨(mul_one _).symm, hx, fun _ _ => rfl⟩
  rw [evolve_read (advance P) (P.inside j) Subtype.val (fun f =>
      Finset.sum_subtype _ (fun _ => Iff.rfl) f) (letters P j) t _ _ R he hd x h0,
    ratio_sum P ht j H]
  unfold obs insertOne H
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem moment_step {t : ℝ} (ht : 0 < t) (R : Finset (Patch.Bonds l))
    {I : Finset ↥G} {j : ↥G} (hj : j ∉ I) (hsub : P.inside j ⊆ R)
    (F : Perm (X l) → ℝ) :
    moment P t R (insert j I) F =
      moment P t (R \ Patch.touch (Axis.slide B j.val)) I (insertOne P j F) := by
  let U := Patch.touch (Axis.slide B j.val)
  let L := R \ U
  have hdis : Disjoint L (P.inside j) := by
    refine disjoint_left.mpr fun e he hin => ?_
    exact (mem_sdiff.mp he).2 (P.sub j hin)
  have hcomm : ∀ d ∈ L, ∀ e ∈ P.inside j, Function.Commute (advance P d) (advance P e) :=
    fun _ hd _ he => advance_commute P j he (mem_sdiff.mp hd).2
  have hcut : L ∪ P.inside j ⊆ R := union_subset sdiff_subset hsub
  have hz (x : State l G) (h : x.2 j = none) : obs P t (insert j I) F x = 0 := by
    simp only [obs, factor, prod_insert hj]
    simp [pay,h]
  have hk (e : Patch.Bonds l) (he : e ∈ R) (hn : e ∉ L ∪ P.inside j) (x : State l G) :
      (advance P e x).2 j = none := by
    have hne : e ∉ P.inside j := fun h => hn (mem_union_right _ h)
    have hu : e ∈ U := by
      by_contra h
      exact hn (mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩))
    dsimp only [U] at hu
    simp [advance,hne,hu]
  unfold moment
  rw [evolve_restrict _ hcut t _ (fun x => x.2 j = none) hz
      (fun _ _ _ h => advance_dead P h) hk,
    evolve_split _ L (P.inside j) hdis hcomm]
  refine evolve_congr _ _ _ _ _ (fun x => x.2 j = some 1)
    (inside_moment P ht hj F) ?_ _ rfl
  intro e he x h
  exact (advance_out P j (mem_sdiff.mp he).2 x).trans h

end FTOD.EndWindow.Last
