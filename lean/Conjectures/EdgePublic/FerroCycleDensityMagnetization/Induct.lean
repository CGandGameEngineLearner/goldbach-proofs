import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Levels

noncomputable section
namespace FTOD.CD
open Finset Press Filter
open scoped Classical Topology

def ScalarStep : Prop := ∀ {I : Type} [Fintype I], 2 ≤ Fintype.card I →
  ∀ {ε : ℝ}, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 < d → ∃ D : ℝ, 0 < D ∧
  ∀ {Ω J : Type} [Fintype Ω] [Fintype J] (w : Ω → ℝ) (y : Ω → J → I → Bool)
    (χ : Ω → J → ℝ) {t : ℝ}, 0 < t → t ≤ 1 → (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    (∀ u j, |χ u j| ≤ 1) → Safe w y χ →
    (∀ A : Finset I, A ≠ univ → Calm w (fun u j => up A (y u j)) η (d*t)) →
    Calm w χ ε (D*t)

def SafeStep : Prop := ∀ {I J : Type} [Fintype I] [Fintype J] {l : ℕ}
    (e : J → I → X l), Function.Injective (Function.uncurry e) → 2 ≤ Fintype.card I →
    ∀ {β t : ℝ}, 0 < β → 0 < t →
    Safe (diagLaw l β t) (fun u j i => u (e j i)) (pattern e)

variable {I J : Type} [Fintype I] [Fintype J] {l : ℕ} {β t ε d : ℝ}

lemma low_pattern (A : Finset I) (hA : UnitCost A ε d) (e : J → I → X l)
    (he : Function.Injective (Function.uncurry e)) (hb : 0 < β) (ht : 0 < t) (ht' : t ≤ 1) :
    Calm (diagLaw l β t) (fun u j => up A (fun i => u (e j i))) ε (d*t) := by
  let e' (j : J) (i : A) := e j i
  have hf : Function.Injective (Function.uncurry e') := by
    rintro ⟨j,i⟩ ⟨k,a⟩ hij
    have hm : (j,i.val) = (k,a.val) := he hij
    exact Prod.ext (congrArg (@Prod.fst J I) hm) (Subtype.ext (congrArg (@Prod.snd J I) hm))
  have eq : (fun u j => up A (fun i => u (e j i))) = pattern e' := by
    funext u j
    simp only [pattern,up,mem_univ,true_implies,e',Subtype.forall]
  rw [eq]
  exact hA e' hf hb ht ht'

lemma cost_cap (hs : ScalarStep) (hu : SafeStep) (n : ℕ) :
    ∀ (I : Type) [Fintype I], Fintype.card I ≤ n →
    ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ UnitCost I ε d := by
  induction n with
  | zero =>
    intro I inst hi ε he
    exact single_base (by omega) he
  | succ n ih =>
    intro I inst hi ε he
    by_cases hn : 2 ≤ Fintype.card I
    · obtain ⟨η,hη,hD⟩ := hs hn he
      have aux : ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ A : Finset I, A ≠ univ → UnitCost A η v := by
        refine eventually_all.mpr fun A => ?_
        by_cases h : A = univ
        · exact Eventually.of_forall fun _ ha => (ha h).elim
        have hx := card_lt_card (ssubset_univ_iff.mpr h)
        rw [card_univ] at hx
        obtain ⟨d,hd,hc⟩ := ih A (by rw [Fintype.card_coe];omega) η hη
        exact (below_unit hd hc).mono fun _ hv _ => hv
      obtain ⟨d,hd,hc⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and aux).exists
      obtain ⟨D,hpos,h⟩ := hD d hd
      refine ⟨D,hpos,?_⟩
      intro l β t J it e hf hb ht ht'
      apply h _ _ _ ht ht' (Disc.mass_nonneg hb t) (Disc.mass_one _ hb _) _
        (hu e hf hn hb ht)
      · exact fun A hA => low_pattern A (hc A hA) e hf hb ht ht'
      · intro u j
        unfold pattern up
        split <;> norm_num
    · exact single_base (by omega) he

end FTOD.CD
