import Conjectures.EdgePublic.TothMarkedLongGaps.ColorBase
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
open Filter Topology

private abbrev Space (m : ℕ) := (Fin m → ℝ) × (ℕ → ℝ)

private def box (m : ℕ) : Set (Space m) :=
  (Set.univ.pi fun _ : Fin m => Set.Icc (0:ℝ) 1) ×ˢ
  (Set.univ.pi fun _ : ℕ => Set.Icc (0:ℝ) 1)

private lemma close_eval {p : ℕ → Space m × Space m} {z : Space m × Space m}
    {φ : ℕ → ℕ} (hm : StrictMono φ) (ht : Tendsto (p ∘ φ) atTop (𝓝 z))
    (g : Space m → ℝ) (hg : Continuous g)
    (hb : ∀ n, |g (p n).1 - g (p n).2| ≤ 1/((n:ℝ)+1)) : g z.1 = g z.2 := by
  have h := (((hg.comp continuous_fst).sub (hg.comp continuous_snd)).abs).continuousAt.tendsto.comp ht
  have h' : |g z.1 - g z.2| ≤ 0 :=
    le_of_tendsto_of_tendsto' h (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm.tendsto_atTop)
      (fun i => hb (φ i))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h')

theorem exists_mod (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ)
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ L : ℝ, 0 ≤ L ∧ ModTest f ε L := by
  by_contra hn
  unfold ModTest at hn
  push Not at hn
  have haux (n : ℕ) : ∃ z : Space m × Space m, z ∈ box m ×ˢ box m ∧
      (∀ i, |z.1.1 i - z.2.1 i| ≤ 1/((n:ℝ)+1)) ∧
      (∀ j, |z.1.2 j - z.2.2 j| ≤ 1/((n:ℝ)+1)) ∧
      ε ≤ |Function.uncurry f z.1 - Function.uncurry f z.2| := by
    obtain ⟨a,b,x,y,ha,hb',hx,hy,r,hr,h₁,h₂,h₃⟩ := hn (2*((n:ℝ)+1)) (by positivity)
    have hr' : r ≤ 1/((n:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [abs_sub (f a x) (f b y), hb a x, hb b y]
    exact ⟨((a,x),(b,y)), ⟨⟨fun i _ => ha i, fun j _ => hx j⟩, fun i _ => hb' i, fun j _ => hy j⟩,
      fun i => (h₁ i).trans hr', fun j => (h₂ j).trans hr',
      (le_add_of_nonneg_right (by positivity)).trans h₃.le⟩
  choose p hp h₁ h₂ h₃ using haux
  have hK : IsCompact (box m) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨z,_,φ,hφ,ht⟩ := (hK.prod hK).tendsto_subseq hp
  have he : z.1 = z.2 := by
    apply Prod.ext
    · exact funext fun i => close_eval hφ ht (fun x => x.1 i)
        ((continuous_apply i).comp continuous_fst) (fun n => h₁ n i)
    · exact funext fun i => close_eval hφ ht (fun x => x.2 i)
        ((continuous_apply i).comp continuous_snd) (fun n => h₂ n i)
  have hl : ε ≤ |Function.uncurry f z.1 - Function.uncurry f z.2| :=
    ge_of_tendsto' ((((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs).continuousAt.tendsto.comp ht)
      (fun n => h₃ (φ n))
  rw [he, sub_self, abs_zero] at hl
  exact hε.not_ge hl

end
end Mark783
