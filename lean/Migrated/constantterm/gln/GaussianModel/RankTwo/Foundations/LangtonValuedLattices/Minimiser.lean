-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Hull
import GaussianModel.RankTwo.Foundations.ValuedFields.Minimisers

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {w : Weight P} {M J J' X Y Z : K.Mod ι} {B C : P → K.Mod ι} {Λ Λ' : ℝ}
  {S : Set Site}

namespace Weight

namespace IsLenMinimiser

variable (h : w.IsLenMinimiser Λ M B J)
include h

theorem cost_minimiser_length_le (i : X ≤ M) (v : M ≲ X := by within) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    len M J + Λ * w.lenShare B J ≤ len M X + Λ * w.lenShare B X := h.eq.trans_le (w.lenHull_le Λ B i)

theorem tangent (Λ' : ℝ) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ' := by positivity) :
    w.lenHull Λ' M B ≤ w.lenHull Λ M B + (Λ' - Λ) * w.lenShare B J := by linarith [w.lenHull_le Λ' B h.le h.within, h.eq]

theorem len_le (i : X ≤ M) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) : len X J ≤ Λ * w.lenShare (fun z => B z ⊔ J) X := by
  have := h.le; have := h.within
  have := h.cost_minimiser_length_le (sup_le i h.le)
  rw [w.lenShare_sup B X J, len_eq_of_le_left i J] at this; linarith

theorem le_len (X) (v : M ≲ X := by within) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    Λ * w.lenShare (fun z => B z ⊔ X) J ≤ len J X := by
  have := h.le; have := h.within
  grw [w.lenShare_mono (fun z => sup_le_sup_left (inf_le_right (a := J) (b := X)) (B z)) (le_refl J), w.lenShare_quot inf_le_left B]
  linarith [h.cost_minimiser_length_le (X := J ⊓ X) (inf_le_left.trans h.le), len_add (inf_le_left (b := X)) h.le (by within), len_inf J X]

theorem le_of_lenShare (i : X ≤ M) (z : w.lenShare B X = 0) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) : X ≤ J :=
  le_of_len (i.trans_within h.within) (by grw [h.len_le i, w.lenShare_quot_le B X J, z, mul_zero])

theorem lengthDeficit_self (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) : w.lengthDeficit Λ J B = 0 :=
  have := h.le
  (w.lengthDeficit_le fun X _ v => by simpa using h.le_len X (h.within.trans v)).antisymm (w.lengthDeficit_nonneg Λ J B)

theorem lengthDeficit_eq (u : M ≲ᵤ B := by within_all) : w.lengthDeficit Λ M B = Λ * w.lenShare (fun z => B z ⊔ J) M - len M J := by
  rw [lengthDeficit, ← h.eq, w.lenShare_quot h.le B]; ring

theorem restrict (lo : J ≤ X) (hi : X ≤ M) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) : w.IsLenMinimiser Λ X B J :=
  have := h.within
  ⟨lo, by within, le_antisymm (by linarith [w.lenHull_le_add_len Λ M X B, h.eq, len_add lo hi this]) (w.lenHull_le Λ B lo)⟩

theorem le_of_lt (h' : w.IsLenMinimiser Λ' X B J') (p : Λ < Λ') (i : X ≤ M) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) : J' ≤ J := by
  have := h.within; have := h'.le
  have a := h.len_le (h'.le.trans i)
  have b := h'.le_len J (l := l.trans p.le)
  exact le_of_len (by within) (a.trans (mul_nonpos_of_nonneg_of_nonpos l (by nlinarith)))

protected theorem move (g) : w.IsLenMinimiser Λ (move g M) (fun z => move g (B z)) (move g J) :=
  ⟨by simpa using h.le, by simpa using h.within, by simpa [len_move] using h.eq⟩

end IsLenMinimiser

variable (w)

theorem continuousOn_lenShare (B : P → K.Mod ι) : ContinuousOn (w.lenShare B) {Y | Y ≲ᵤ B} :=
  continuousOn_of_len w.mass fun X _ Y y v _ => by linarith [w.lenShare_le_add_len B X Y v y, mul_nonneg w.mass_nonneg (len_nonneg Y X)]

theorem exists_isLenMinimiser (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    ∃ J, IsGreatest {J | w.IsLenMinimiser Λ M B J} J := by
  obtain ⟨t, p, z⟩ := u.exists_pos
  have i := twist_le M p.le
  have s := Submodular.of_len (f := fun J => len M J + Λ * w.lenShare B J) i (1 + Λ * w.mass)
    (fun X x Y y => by linarith [mul_le_mul_of_nonneg_left (w.lenShare_submodular B X Y) l, len_submodular_right M X Y]) fun X Y a b c => by
      refine _root_.abs_le.2 ⟨?_, ?_⟩ <;> linarith [mul_le_mul_of_nonneg_left (w.lenShare_le_add_len B Y X) l, len_add b c (by within), len_nonneg Y X,
        mul_le_mul_of_nonneg_left (w.lenShare_le_lenShare B b) l]
  obtain ⟨J, ⟨j, m⟩, g⟩ : ∃ J, IsGreatest _ J := ⟨_, s.isGreatest⟩
  refine ⟨J, ⟨j.2, by within, le_antisymm (w.le_lenHull_of_le z i fun X a b _ => m ⟨b, a⟩) (w.lenHull_le Λ B j.2)⟩, fun X x => ?_⟩
  exact g ⟨⟨IsLenMinimiser.le_of_lenShare x i (w.lenShare_eq_zero z), x.1⟩, fun Y y => IsLenMinimiser.cost_minimiser_length_le x y.2⟩

@[irreducible] def lenMinimiser (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) : K.Mod ι := Classical.epsilon (IsGreatest {J | w.IsLenMinimiser Λ M B J})

theorem isGreatest_lenMinimiser (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    IsGreatest {J | w.IsLenMinimiser Λ M B J} (w.lenMinimiser Λ M B) := by
  unfold lenMinimiser; exact Classical.epsilon_spec (w.exists_isLenMinimiser Λ M B)

theorem isLenMinimiser (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.IsLenMinimiser Λ M B (w.lenMinimiser Λ M B) := (w.isGreatest_lenMinimiser Λ M B).1

theorem lies_lenMinimiser (Λ : ℝ) (c : S.Countable) (m : Lies S M) (b : ∀ z, Lies S (B z)) (u : M ≲ᵤ B := by within_all)
    (l : 0 ≤ Λ := by positivity) : Lies S (w.lenMinimiser Λ M B) := lies_of_move_le c fun g f => (w.isGreatest_lenMinimiser Λ M B).2 <| by
  simpa [Lies.fixed m f, Lies.fixed (b _) f] using (w.isLenMinimiser Λ M B).move g

theorem isGreatest_lenKer (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) :
    IsGreatest {Y | Y ≤ M ∧ w.lenShare B Y = 0} (w.lenKer M B) := by
  suffices h : ∃ J, IsGreatest {Y | Y ≤ M ∧ w.lenShare B Y = 0} J by rw [lenKer, dite_eq_left h]; exact h.choose_spec
  obtain ⟨t, p, z⟩ := u.exists_pos
  have i := twist_le M p.le
  obtain ⟨J, ⟨j, e⟩, g⟩ := exists_isGreatest_zero i (w.lenShare_eq_zero z).le ((w.continuousOn_lenShare B).mono fun _ h => u.of_within h.2.within)
    fun X x Y y => w.lenShare_sup_le B X Y
  exact ⟨J, ⟨j, e.antisymm (w.lenShare_nonneg B J)⟩, fun X x => g ⟨x.1, x.2.le⟩⟩

@[simp] theorem lenKer_le (M : K.Mod ι) (B : P → K.Mod ι) : w.lenKer M B ≤ M := by
  unfold lenKer; split_ifs with h
  exacts [h.choose_spec.1.1, bot_le]

@[simp] theorem lenShare_lenKer (M : K.Mod ι) (B : P → K.Mod ι) : w.lenShare B (w.lenKer M B) = 0 := by
  unfold lenKer; split_ifs with h
  exacts [h.choose_spec.1.2, by simp]

theorem le_lenKer_iff (u : M ≲ᵤ B := by within_all) : Y ≤ w.lenKer M B ↔ Y ≤ M ∧ w.lenShare B Y = 0 :=
  have i := w.lenKer_le M B
  ⟨fun h => ⟨h.trans i, le_antisymm (by simpa using w.lenShare_le_lenShare B h) (w.lenShare_nonneg B Y)⟩, fun h => (w.isGreatest_lenKer M B).2 h⟩

theorem le_lenKer (i : Y ≤ M) (z : w.lenShare B Y ≤ 0) (u : M ≲ᵤ B := by within_all) : Y ≤ w.lenKer M B :=
  (w.le_lenKer_iff).2 ⟨i, z.antisymm (w.lenShare_nonneg B Y)⟩

theorem le_lenKer_of_le (i : Y ≤ M) (z : ∀ z, Y ≤ B z) (u : M ≲ᵤ B := by within_all) : Y ≤ w.lenKer M B := w.le_lenKer i (w.lenShare_eq_zero z).le

@[gcongr] theorem lenKer_mono (i : X ≤ M) (b : ∀ z, B z ≤ C z) (u : M ≲ᵤ B := by within_all) : w.lenKer X B ≤ w.lenKer M C :=
  have k := (w.lenKer_le X B).trans i
  w.le_lenKer k (by simpa using w.lenShare_mono b (le_refl (w.lenKer X B))) (u.mono b)

end Weight
end RankTwoForms
