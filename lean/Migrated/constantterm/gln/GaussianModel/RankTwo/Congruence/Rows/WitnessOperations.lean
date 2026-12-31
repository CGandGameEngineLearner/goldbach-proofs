-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Congruence.Rows.ExponentIncrease
import GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LengthContinuity
import GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Congruence.Witness
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {T : Set Site} {M M' X Y Z : K.Mod Unit} {a i : K.Sub Unit} {e e' θ : ℝ}
  {A I : P → K.Sub Unit} (W : Witness M A I θ)

theorem len_block (x : Lies Tᶜ X) (y : Lies Tᶜ Y) (ha : On Tᶜ a) (hi : On T i) (w : X ≲ Y) :
    len X (Y ⊔ sub (a ⊔ i)) = len X (Y ⊔ sub a) * (1 - rk i) := by
  simpa [sup_comm, mul_comm, excess_of_ge₂ le_top] using len_mul_values (Z := ball 0) (a := i) (by simp) (by simpa) x y ha .rfl (by within)

theorem gain_anti (h : 0 < e) (le : e ≤ e') (a i) : W.gain e' a i ≤ W.gain e a i := by
  simp only [gain_eq, without, sup_right_comm _ (twist _ _)]
  exact sum_le_sum fun l _ => len_sup_twist_div_anti _ _ h le

def shift (t : ℝ) : Witness (twist t M) A I θ := { W with
  Z l := twist t (W.Z l)
  le l := twist_comm t _ M ▸ (twist t).mono (W.le l)
  lies l := Lies.twist (W.lies l) t
  lies_base l := Lies.twist (W.lies_base l) t }

@[simp] theorem gain_shift (t e a i) : (W.shift t).gain e a i = W.gain e a i := by
  rw [gain_eq, gain_eq]
  refine sum_congr rfl fun (l : Fin W.length) _ => ?_
  rw [← len_twist t (W.Z l) (W.without e l ⊔ _) ⟨e, le_sup_of_le_left le_sup_right⟩]
  simp only [without, Hom.map_sup, Hom.map_finsetSup, twist_sub, twist_comm t]; rfl

def conj (g : Equiv.Perm Site) (m : move g M = M) (o : ∀ z, perm g (A z) = A z) : Witness M A I θ := { W with
  Z l := move g (W.Z l)
  le l := by simpa [m] using (move g).mono (W.le l)
  copy l := g * W.copy l
  lies l := by rw [Equiv.Perm.coe_mul, Set.image_comp, ← g.image_compl]; exact Lies.image (W.lies l) g
  on_kernel l z := by rw [Equiv.Perm.coe_mul, Set.image_comp, ← g.image_compl]; exact o z ▸ On.image (W.on_kernel l z) g
  lies_base l := by rw [Equiv.Perm.coe_mul, Set.image_comp, ← g.image_compl]; simpa only [m] using Lies.image (W.lies_base l) g }

def mono (h : M ≤ M') (m : ∀ l, Lies (W.copy l '' W.sites)ᶜ M') : Witness M' A I θ :=
  { W with le l := (W.le l).trans ((twist _).mono h), lies_base := m }

theorem gain_le_mono (h : M ≤ M') (m : ∀ l, Lies (W.copy l '' W.sites)ᶜ M') (b : M' ≲ ball 0) (z : 0 < e)
    (ha : ∀ l, On (W.copy l '' W.sites)ᶜ a) (hi : On W.sites i) :
    W.gain e a i ≤ (W.mono h m).gain e a i + W.length * (gens M' (M ⊔ sub a) * (1 - rk i)) := by
  have E : (W.mono h m).gain e a i = ∑ l, len (W.Z l) (W.without e l ⊔ sub (a ⊔ perm (W.copy l) i) ⊔ M') / e :=
    (gain_eq ..).trans <| sum_congr rfl fun (l : Fin W.length) _ => by
      change len (W.Z l) (M' ⊔ (univ.erase l).sup W.Z ⊔ twist e (W.Z l) ⊔ sub (a ⊔ perm (W.copy l) i)) / e = _
      rw [sup_comm _ M']; simp only [without, ← sup_assoc, sup_of_le_left h]
  rw [E, gain_eq, ← sub_le_iff_le_add', ← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ (gens M' (M ⊔ sub a) * (1 - rk i)) fun l _ => ?_).trans (by simp)
  have i0 : 0 ≤ 1 - rk i := by simpa using rk_le_card i
  have c : M ⊔ sub (a ⊔ perm (W.copy l) i) ≤ W.without e l ⊔ sub (a ⊔ perm (W.copy l) i) := sup_le_sup_right (le_sup_left.trans le_sup_left) _
  have t : twist e (W.Z l) ≤ W.without e l ⊔ sub (a ⊔ perm (W.copy l) i) := le_sup_of_le_left le_sup_right
  generalize W.without e l ⊔ _ = C at c t ⊢
  have s := len_split (Y := W.Z l ⊔ C) M' le_sup_right
  rw [len_sup, len_sup_of_le le_sup_left] at s
  have k := len_sup_twist_mono (inf_le_right : (W.Z l ⊔ C) ⊓ M' ≤ _) c z.le
  rw [sup_of_le_left (a := C) (by grw [inf_le_left, Hom.map_sup, t, twist_le C z.le]; simp), sup_right_comm M,
    len_block (m l) (Class.sup _ (W.lies_base l) (Lies.twist (m l) e)) (ha l) (On.image hi _) (by within), Emb.rk_eq, sup_right_comm M] at k
  grw [len_sup_twist_le _ _ z.le] at k
  rw [← sub_div, div_le_iff₀' z]; linarith

end RankTwoForms.Congruence.Witness
