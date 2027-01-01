import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Levels
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockSpinSolo

noncomputable section
namespace FTOD.FixedClock.Spin
open Finset CD
open scoped Classical Topology

open Filter

variable {Ω J I : Type} [Fintype Ω] [Fintype J] [Fintype I]
  {w : Ω → ℝ} {y : Ω → J → I → Bool} {t ε d : ℝ}

def Window (w : Ω → ℝ) (y : Ω → J → I → Bool) (t : ℝ) :=
  Good w (fun u (p : J × I) => y u p.1 p.2) t

def Price (I : Type) [Fintype I] (g : (I → Bool) → ℝ) (ε d : ℝ) :=
  ∀ {Ω J : Type} [Fintype Ω] [Fintype J] {w : Ω → ℝ} {y : Ω → J → I → Bool}
    {t : ℝ}, Window w y t → Calm w (fun u j => g (y u j)) ε (d*t)

def Cheap (I : Type) [Fintype I] (g : (I → Bool) → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d in 𝓝[>] (0:ℝ), Price I g ε d

lemma Price.below {g : (I → Bool) → ℝ} (h : Price I g ε d) (hd : 0 < d) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Price I g ε δ := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hd)] with δ hδ hv
  intro Ω J hΩ hJ w y t H
  unfold Window at H
  exact shrink H.nn H.sum (h H) (mul_nonneg (le_of_lt hδ) H.ht.le)
    (mul_le_mul_of_nonneg_right (le_of_lt hv) H.ht.le)

lemma Price.restrict (A : Finset I) (h : Price A (up univ) ε d) :
    Price I (up A) ε d := by
  intro Ω J hΩ hJ w y t H
  let f (p : J × A) : J × I := (p.1,p.2)
  have hf : Function.Injective f := by
    rintro ⟨j,i⟩ ⟨k,a⟩ hij
    exact Prod.ext (congrArg (@Prod.fst J I) hij) (Subtype.ext (congrArg (@Prod.snd J I) hij))
  unfold Window at H
  have hh := h (y:=fun u j (i : A) => y u j i) (H.sub hf)
  have eq : (fun u j => up A (y u j)) = fun u j => up univ (fun i : A => y u j i) := by
    funext u j
    simp only [up,mem_univ,true_implies,Subtype.forall]
  rw [eq]
  exact hh

lemma Price.single (hn : Fintype.card I ≤ 1) (hd : 0 < d) (hd' : d ≤ 1/4)
    (he : 16*d ≤ ε) : Price I (up univ) ε d := by
  intro Ω J hΩ hJ w y t H
  unfold Window at H
  rcases isEmpty_or_nonempty I with hem|hi
  · intro c hc
    have := H.ht
    have hp : 0 < ε := by linarith
    simp only [up,IsEmpty.forall_iff,ite_true,mu,mul_one,H.sum,sub_self,mul_zero,
      sum_const_zero,Real.exp_zero]
    exact Real.one_le_exp_iff.mpr (by positivity)
  obtain ⟨i⟩ := hi
  have hi : ∀ a : I, a = i := fun a => Fintype.card_le_one_iff.mp hn _ _
  have hf : Function.Injective (fun j : J => (j,i)) := fun _ _ h => congrArg Prod.fst h
  have hh := solo (H.sub hf) (p:=d*t) (mul_pos hd H.ht).le
    (by linarith only [mul_le_mul_of_nonneg_right hd' H.ht.le])
  have eq : (fun u j => up univ (y u j)) = fun u j => bit (y u j i) := by
    funext u j
    have hq : (∀ x ∈ (univ : Finset I), y u j x = true) ↔ y u j i = true :=
      ⟨fun a => a _ (mem_univ _), fun a x _ => (hi x).symm ▸ a⟩
    unfold up bit
    simp only [hq]
  rw [eq]
  intro c hc
  apply (hh c hc).trans
  rw [Real.exp_le_exp,← mul_assoc 16 d t,mul_div_cancel_right₀ _ H.ht.ne']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (mul_pos hd H.ht).le)
    (Nat.cast_nonneg _)

theorem all_up (n : ℕ) : ∀ I : Type, ∀ [Fintype I], Fintype.card I ≤ n → Cheap I (up univ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I inst hn ε he
    by_cases hk : 2 ≤ Fintype.card I
    · obtain ⟨η,hη,hD⟩ := CD.scalar hk he
      have aux : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ A : Finset I, A ≠ univ → Price I (up A) η d := by
        refine eventually_all.mpr fun A => ?_
        by_cases h : A = univ
        · exact Eventually.of_forall fun _ hA => (hA h).elim
        have hx := card_lt_card (ssubset_univ_iff.mpr h)
        rw [card_univ] at hx
        have hy := ih A.card (by omega) A (Fintype.card_coe _).le η hη
        exact hy.mono fun _ hv _ => Price.restrict A hv
      obtain ⟨d,hd,hc⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and aux).exists
      obtain ⟨D,hp,h⟩ := hD d hd
      refine Price.below ?_ hp
      intro Ω J io ij w y t H
      unfold Window at H
      apply h _ _ _ H.ht H.small H.nn H.sum _ (Good.safe H hk)
      · exact fun A hA => hc A hA H
      · intro u j
        unfold up
        split <;> norm_num
    have hh : 0 < min ((1:ℝ)/4) (ε/16) := by positivity
    refine Price.below (Price.single (by omega) hh (min_le_left _ _) ?_) hh
    linarith only [show min ((1:ℝ)/4) (ε/16) ≤ ε/16 from min_le_right _ _]

end FTOD.FixedClock.Spin
