import Conjectures.Bsd.ClosureDotPort02.NSAAbsBand
import Conjectures.Bsd.LfunctionRational.Part01
import Mathlib.Order.Filter.CountableInter

/- [NEED-PC1] Ordinary bottom-scale slow and swell filters on the actual
   bounded-history hyperreal carrier. Adapted from OpenAI/math revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, NSA/Slow blob
   b54682222d0b7bcf8d172f43ed1fcccbf7eb9db7. Use the accepted Growth
   predicates and the fixed-type interval saturation instead of any rule
   for arbitrary predicates.
   SPDX-License-Identifier: Apache-2.0 -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter ShelfModel GermKit Growth

section FieldRules
universe u
variable {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

theorem much_two_one_iff_band (c : α) :
    Growth.Much (2 : α) c 1 ↔ ∀ n : ℕ, |c| < ((2 : α) ^ n)⁻¹ := by
  have h2 : |(2 : α)| = 2 := abs_of_nonneg (by norm_num)
  unfold Growth.Much Growth.Grow
  simp only [h2, max_self, abs_one, not_exists, not_le]
  constructor
  · intro h n
    have hp : 0 < (2 : α) ^ n := by positivity
    rw [← one_div, lt_div_iff₀ hp]
    simpa only [mul_comm] using h n
  · intro h n
    have hp : 0 < (2 : α) ^ n := by positivity
    have hn := h n
    rw [← one_div, lt_div_iff₀ hp] at hn
    simpa only [mul_comm] using hn

theorem much_two_from_one_iff (c : α) :
    Growth.Much (2 : α) 1 c ↔ ∀ n : ℕ, (2 : α) ^ n < |c| := by
  have h2 : |(2 : α)| = 2 := abs_of_nonneg (by norm_num)
  simp only [Growth.Much, Growth.Grow, h2, max_self, abs_one,
    mul_one, not_exists, not_le]

theorem much_zero_two_one : Growth.Much (2 : α) 0 1 :=
  (much_two_one_iff_band 0).mpr (fun n => by
    rw [abs_zero]
    positivity)

theorem much_max_two_one {c d : α} (hc : Growth.Much 2 c 1)
    (hd : Growth.Much 2 d 1) : Growth.Much 2 (max c d) 1 := by
  rcases le_total c d with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem much_inv_from_one {c : α} (hc : 0 < c) (h : Growth.Much 2 c 1) :
    Growth.Much 2 1 c⁻¹ := by
  apply (much_two_from_one_iff _).mpr
  intro n
  have hn := (much_two_one_iff_band c).mp h n
  rw [abs_of_pos hc] at hn
  rw [abs_of_pos (inv_pos.mpr hc)]
  simpa only [inv_inv] using
    (inv_lt_inv₀ (show 0 < ((2 : α) ^ n)⁻¹ by positivity) hc).mpr hn

theorem much_inv_to_one {c : α} (hc : 0 < c) (h : Growth.Much 2 1 c) :
    Growth.Much 2 c⁻¹ 1 := by
  apply (much_two_one_iff_band _).mpr
  intro n
  have hn := (much_two_from_one_iff c).mp h n
  rw [abs_of_pos hc] at hn
  rw [abs_of_pos (inv_pos.mpr hc)]
  exact (inv_lt_inv₀ hc (show 0 < (2 : α) ^ n by positivity)).mpr hn

end FieldRules

section RepConstants

universe u
variable {α : Type u} [Field α]

theorem rep_field_zero (j : Stage) :
    Rep j (0 : Hy α) (fun _ => (0 : α)) := by
  have h : std (0 : α) = (0 : Hy α) := (supportedStdHom α).map_zero
  exact h ▸ rep_std j 0

theorem rep_field_natCast (j : Stage) (n : ℕ) :
    Rep j (n : Hy α) (fun _ => (n : α)) := by
  have h : std (n : α) = (n : Hy α) := map_natCast (supportedStdHom α) n
  exact h ▸ rep_std j (n : α)

theorem rep_field_pow2inv (j : Stage) (n : ℕ) :
    Rep j (((2 : Hy α) ^ n)⁻¹) (fun _ => ((2 : α) ^ n)⁻¹) := by
  have h2 : (supportedStdHom α) 2 = (2 : Hy α) := map_ofNat (supportedStdHom α) 2
  have h : std (((2 : α) ^ n)⁻¹) = (((2 : Hy α) ^ n)⁻¹) := by
    change (supportedStdHom α) (((2 : α) ^ n)⁻¹) = _
    rw [map_inv₀, map_pow, h2]
  exact h ▸ rep_std j (((2 : α) ^ n)⁻¹)

end RepConstants

def positiveTinyIndex : Hy ℝ :=
  Lift.map (fun n : ℕ => ((n : ℝ) + 1)⁻¹) idx

theorem positiveTinyIndex_rep :
    Rep .first positiveTinyIndex (fun i => ((i.idx : ℝ) + 1)⁻¹) :=
  Lift.rep_map _ (rep_germ .first Sample.idx)

theorem positiveTinyIndex_pos : 0 < positiveTinyIndex := by
  apply (Rep.field_lt (rep_field_zero .first) positiveTinyIndex_rep).mpr
  exact Filter.Eventually.of_forall (fun i => by positivity)

theorem positiveTinyIndex_much : Growth.Much 2 positiveTinyIndex 1 := by
  apply (much_two_one_iff_band _).mpr
  intro n
  rw [abs_of_pos positiveTinyIndex_pos]
  apply (Rep.field_lt positiveTinyIndex_rep (rep_field_pow2inv .first n)).mpr
  change ∀ᶠ w in full, ((w.idx : ℝ) + 1)⁻¹ < ((2 : ℝ) ^ n)⁻¹
  refine (ShelfModel.idx_ge (fun _ => (2 : ℕ) ^ n)).mono ?_
  intro w hw
  have hcast : (2 : ℝ) ^ n ≤ (w.idx : ℝ) := by exact_mod_cast hw
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)

def Slow : Filter (Hy ℝ) where
  sets := {s | ∃ c : Hy ℝ, Growth.Much 2 c 1 ∧
    ∀ ε, 0 < ε → Growth.Much 2 ε 1 → c ≤ ε → ε ∈ s}
  univ_sets := ⟨0, much_zero_two_one, fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨c,h,u⟩ sub
    exact ⟨c,h,fun ε p t r => sub (u ε p t r)⟩
  inter_sets := by
    rintro _ _ ⟨c,h,u⟩ ⟨d,g,v⟩
    exact ⟨max c d, much_max_two_one h g, fun ε p t r =>
      ⟨u ε p t ((le_max_left _ _).trans r),v ε p t ((le_max_right _ _).trans r)⟩⟩

def Swell : Filter (Hy ℝ) := Slow.map (·⁻¹)

theorem eventually_slow_iff {P : Hy ℝ → Prop} :
    (∀ᶠ ε in Slow, P ε) ↔ ∃ c : Hy ℝ, Growth.Much 2 c 1 ∧
      ∀ ε, 0 < ε → Growth.Much 2 ε 1 → c ≤ ε → P ε :=
  Iff.rfl

instance : Slow.NeBot := by
  rw [neBot_iff]
  intro eq
  obtain ⟨c,h,u⟩ := (eventually_slow_iff (P := fun _ => False)).mp (eq.symm ▸ eventually_bot)
  exact u (max c positiveTinyIndex)
    (positiveTinyIndex_pos.trans_le (le_max_right _ _))
    (much_max_two_one h positiveTinyIndex_much) (le_max_left _ _)

instance : Swell.NeBot := by unfold Swell; infer_instance

private theorem upper_seq_tiny (c : ℕ → Hy ℝ) (h : ∀ i, Growth.Much 2 (c i) 1) :
    ∃ b : Hy ℝ, Growth.Much 2 b 1 ∧ ∀ i, c i ≤ b := by
  obtain ⟨b, hb⟩ := saturation_absBand c (fun i => ((2 : Hy ℝ) ^ i)⁻¹) (by
    intro n
    obtain ⟨j, _, hm⟩ := Finset.exists_max_image (Finset.range (n+1)) c (by simp)
    exact ⟨c j, fun i hi => ⟨hm _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)),
      (much_two_one_iff_band _).mp (h j) i⟩⟩)
  exact ⟨b, (much_two_one_iff_band b).mpr (fun i => (hb i).2), fun i => (hb i).1⟩

instance : CountableInterFilter Slow where
  countable_sInter_mem := by
    intro S h m
    rcases S.eq_empty_or_nonempty with e | hs
    · rw [e, Set.sInter_empty]
      exact Slow.univ_sets
    obtain ⟨f,rfl⟩ := h.exists_eq_range hs
    choose c hc u using fun i => (eventually_slow_iff (P := (· ∈ f i))).mp (m _ ⟨i,rfl⟩)
    obtain ⟨b,t,hb⟩ := upper_seq_tiny c hc
    refine ⟨b,t,fun ε p q e => Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    exact u i ε p q ((hb i).trans e)

instance : CountableInterFilter Swell := by unfold Swell; infer_instance

theorem slow_pos : ∀ᶠ ε in Slow, 0 < ε :=
  ⟨0, much_zero_two_one, fun _ p _ _ => p⟩

theorem slow_tiny : ∀ᶠ ε in Slow, Growth.Much 2 ε 1 :=
  ⟨0, much_zero_two_one, fun _ _ q _ => q⟩

theorem slow_ge {c : Hy ℝ} (h : Growth.Much 2 c 1) :
    ∀ᶠ ε in Slow, c ≤ ε :=
  ⟨_,h,fun _ _ _ => id⟩

theorem via_slow {P : Hy ℝ → Prop} (h : ∀ᶠ ε in Slow, P ε⁻¹) : ∀ᶠ q in Swell, P q := h

theorem via_swell {P : Hy ℝ → Prop} (h : ∀ᶠ q in Swell, P q⁻¹) : ∀ᶠ ε in Slow, P ε :=
  by simpa only [Swell, eventually_map, inv_inv] using h

theorem swell_pos : ∀ᶠ q in Swell, 0 < q :=
  via_slow (slow_pos.mono fun _ p => inv_pos.mpr p)

theorem swell_inf : ∀ᶠ q in Swell, Growth.Much 2 1 q :=
  via_slow ((slow_pos.and slow_tiny).mono fun _ h => much_inv_from_one h.1 h.2)

theorem swell_le {c : Hy ℝ} (hc : 0 < c) (h : Growth.Much 2 1 c) :
    ∀ᶠ q in Swell, q ≤ c := by
  apply via_slow
  filter_upwards [slow_pos, slow_ge (c := c⁻¹) (much_inv_to_one hc h)] with ε p w
  exact (inv_le_comm₀ p hc).mpr w

end OAI.NumberTheory.RankCircuits.NSA
