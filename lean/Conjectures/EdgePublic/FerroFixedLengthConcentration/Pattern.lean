import Conjectures.EdgePublic.FerroFixedLengthConcentration.Affine
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadBase

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

lemma mix_local (h g : I → ℝ) (f : (I → Bool) → ℝ) (Q : I → Prop)
    (hh : ∀ z, Q z → h z = g z)
    (hf : ∀ b c, (∀ i, Q i → b i = c i) → f b = f c) :
    mix h f = mix g f := by
  suffices ∀ A : Finset I, mix (fun i => if i ∈ A then g i else h i) f = mix h f by
    simpa using (this univ).symm
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert z A hz ih =>
    rw [← ih,← sub_eq_zero]
    rw [mix_step (z:=z) (fun i hi => by simp [hi])]
    by_cases hq : Q z
    · simp [hh z hq]
    have eq (w : {i // i ≠ z} → Bool) : f (plug z true w) = f (plug z false w) := by
      refine hf _ _ fun i hi => ?_
      have hn : i ≠ z := by rintro rfl; contradiction
      rw [plug_ne hn,plug_ne hn]
    simp only [slope,mix,eq,sub_self,mul_zero,sum_const_zero]

variable {l D : ℕ}
def patch (s : ℝ) (A : Finset (Slot l D)) (b : Bits l D) (u : Spins l D) (i : Slot l D) :=
  if i ∈ A then chance s u i else if b i then 1 else 0

lemma patch_coin {s : ℝ} (hs : 0 ≤ s) (A : Finset (Slot l D)) (b : Bits l D)
    (u : Spins l D) (i : Slot l D) : patch s A b u i ∈ Set.Icc (0:ℝ) 1 := by
  unfold patch
  split
  · exact chance_unit hs _ _
  split <;> simp

lemma patch_step (s : ℝ) (A : Finset (Slot l D)) (z : Slot l D) (hz : z ∉ A)
    (p : FixedClock.Path l D) (u : Spins l D) (f : Bits l D → ℝ) :
    mix (patch s A (mask p) u) f - mix (patch s (insert z A) (mask p) u) f =
      (bit p z - chance s u z) * slope z (patch s A (mask p) u) f := by
  rw [mix_step (z:=z) (fun i hi => by simp [patch,hi])]
  simp only [patch,hz,ite_false,mem_insert_self,ite_true,bit]

def halo (B : Finset Z) : Finset Z :=
  B ∪ B.biUnion (fun z => univ.image (fun d : Fin 3 => z + Pi.single d (1:ℤ)))

lemma tip_step (l : ℕ) (x : X l) (z : Z) (d : Fin 3) :
    tip (l:=l) (x + md l z,d) = x + md l (z + Pi.single d (1:ℤ)) := by
  ext i
  by_cases hi : i = d <;> simp [tip,FSM.tip,md,FSM.md,hi,add_assoc]

lemma window_local (B : Finset Z) (x : X l) (s : ℝ)
    (f : Bits l D → ℝ)
    (hf : ∀ b c : Bits l D, (∀ i z, z ∈ B → ∀ d, b (i,x + md l z,d) = c (i,x + md l z,d)) →
      f b = f c)
    (u v : Spins l D)
    (hu : ∀ i : T D, ∀ z ∈ halo B, u i (x + md l z) = v i (x + md l z)) :
    mix (chance s u) f = mix (chance s v) f := by
  apply mix_local _ _ _ (fun j => ∃ i z, z ∈ B ∧ ∃ d, j = (i,x + md l z,d))
  · rintro _ ⟨i,z,hz,d,rfl⟩
    apply chance_local
    · exact fun j => hu j z (mem_union_left _ hz)
    intro j
    dsimp only
    rw [tip_step]
    exact hu j _ (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ (mem_univ d)⟩))
  exact fun b c h => hf _ _ fun i z hz d => h _ ⟨i,z,hz,d,rfl⟩

end FTOD.FLC
