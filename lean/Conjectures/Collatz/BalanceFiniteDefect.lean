import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

theorem Conjectures.Collatz.BalanceFiniteDefect : (by
  classical
  exact (let T : ℕ → ℕ := fun z => if z % 2 = 0 then z / 2 else (3*z+1)/2;
    let c : ℕ → ℕ := fun z => if z % 2 = 0 then 1 else 3;
    let ok : Finset ℕ → ℚ → Prop := fun S d =>
      ∃ v : ℕ → ℚ, (∀ x ∈ S, (x : ℚ) ≤ v x) ∧
        (∀ x ∈ S, T x ∈ S → 0 ≤ 2 * v (T x) - (c x : ℚ) * v x ∧ 2 * v (T x) - (c x : ℚ) * v x ≤ d);
    ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → ∀ d : ℚ, 0 ≤ d →
      (ok S d ↔ (∀ x ∈ S, ∀ p : ℕ, 0 < p → T^[p] x = x → (∀ i : ℕ, i < p → T^[i] x ∈ S) →
        (x : ℚ) ≤ (2 * (x : ℚ) + 1) * d)))) := by
  classical
  intro T c ok S hS d hd
  clear hS
  let w : ℕ → ℚ := fun z => 2 * (z : ℚ) + 1
  have hw (x : ℕ) : 0 < w x := by unfold w; positivity
  have hc (x : ℕ) : (0 : ℚ) < c x := by unfold c; split <;> norm_num
  have step (x : ℕ) : 2 * w (T x) = c x * w x + 1 := by
    unfold w
    exact_mod_cast (show 2 * (2 * T x + 1) = c x * (2 * x + 1) + 1 by
      unfold T c
      split <;> omega)
  constructor
  · rintro ⟨v, hv, hr⟩ x hx p hp hret hs
    let u := fun z => v z - w z * d
    have aux (n : ℕ) (hn : n ≤ p) (hu : 0 < u (T^[n] x)) :
        0 < u x ∧ (0 < n → w x * u (T^[n] x) < w (T^[n] x) * u x) := by
      induction n with
      | zero => exact ⟨hu, by omega⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply'] at hu ⊢
        let y := T^[n] x
        have hmem : T y ∈ S := by
          rw [show T y = T^[n+1] x from (Function.iterate_succ_apply' T n x).symm]
          rcases hn.eq_or_lt with he | hl
          · rwa [he, hret]
          · exact hs _ hl
        have he : 2 * u (T y) ≤ (c y : ℚ) * u y := by
          unfold u
          linarith only [(hr y (hs n hn) hmem).2, congrArg (· * d) (step y)]
        have hy := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℚ) < 2) hu) he) (hc y).le
        obtain ⟨hx', hh⟩ := ih (by omega) hy
        refine ⟨hx', fun _ => ?_⟩
        have hle : w x * u y ≤ w y * u x := by
          by_cases hn0 : n = 0
          · simp [y, hn0]
          exact (hh (by omega)).le
        change w x * u (T y) < w (T y) * u x
        linarith only [mul_le_mul_of_nonneg_left he (hw x).le,
          mul_le_mul_of_nonneg_left hle (hc y).le, congrArg (· * u x) (step y), hx']
    by_contra! h
    have hu : 0 < u (T^[p] x) := by
      rw [hret]
      exact sub_pos.mpr (lt_of_lt_of_le h (hv x hx))
    have ht := (aux p le_rfl hu).2 hp
    rw [hret] at ht
    exact lt_irrefl _ ht
  · intro h
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : S ⊆ S.image T
      · have he := Finset.eq_of_subset_of_card_le hs Finset.card_image_le
        have hm (z) (hz : z ∈ S) : T z ∈ S :=
          he.symm ▸ Finset.mem_image_of_mem T hz
        let f : S → S := fun i => ⟨T i.val, hm i.val i.property⟩
        have hsur : Function.Surjective f := by
          intro i
          obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp (hs i.property)
          exact ⟨⟨z, hz⟩, Subtype.ext heq⟩
        refine ⟨fun z => w z * d, ?_, ?_⟩
        · intro z hz
          let i : S := ⟨z, hz⟩
          obtain ⟨p, hp, hret⟩ := (Finite.injective_iff_surjective.mpr hsur).mem_periodicPts i
          have hh (n : ℕ) : T^[n] z = (f^[n] i).val := by
            induction n with
            | zero => rfl
            | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          apply h z hz p hp ((hh p).trans (congrArg Subtype.val hret))
          intro n _
          rw [hh]
          exact Subtype.property _
        · intro z _ _
          have e := congrArg (· * d) (step z)
          constructor <;> linarith only [e, hd]
      · obtain ⟨x, hx, hmiss⟩ := Finset.not_subset.mp hs
        have hn (z) (hz : z ∈ S) : T z ≠ x :=
          fun e => hmiss (Finset.mem_image.mpr ⟨z, hz, e⟩)
        obtain ⟨v, hv, hr⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
          (fun z hz p hp he hm => h z (Finset.mem_of_mem_erase hz) p hp he
            (fun i hi => Finset.mem_of_mem_erase (hm i hi)))
        let a := if T x ∈ S then 2 * v (T x) / c x else (x : ℚ)
        refine ⟨fun z => if z = x then a else v z, ?_, ?_⟩
        · intro z hz
          dsimp only
          split
          · subst z
            unfold a
            split
            · next ht =>
                apply (le_div_iff₀ (hc x)).mpr
                have htx := hv (T x) (Finset.mem_erase.mpr ⟨hn x hx, ht⟩)
                have e := step x
                unfold w at e
                have h1 : (1 : ℚ) ≤ c x := by unfold c; split <;> norm_num
                linarith only [e, htx, h1]
            · exact le_rfl
          · next hnz => exact hv z (Finset.mem_erase.mpr ⟨hnz, hz⟩)
        · intro z hz ht
          dsimp only
          rw [ite_eq_right (hn z hz)]
          by_cases hz' : z = x
          · subst z
            rw [ite_eq_left rfl, show a = 2 * v (T x) / c x from ite_eq_left ht,
              mul_div_cancel₀ _ (hc x).ne', sub_self]
            exact ⟨le_rfl, hd⟩
          rw [ite_eq_right hz']
          exact hr z (Finset.mem_erase.mpr ⟨hz', hz⟩) (Finset.mem_erase.mpr ⟨hn z hz, ht⟩)
