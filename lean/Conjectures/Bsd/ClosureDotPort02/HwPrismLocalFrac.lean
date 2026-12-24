import Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP

/- Standard local arithmetic for the actual Prism interpolation receiver.
Reuses the local fraction construction from RankCircuits/Spindle/Prism.lean
blob a91b7f11060ed47f9f27a51b3d9487a2f6dd86bd, lines 59–78, and the
collision coherence calculation in Rectangle/Lens/Common.lean
blob 7d9dcedc621bc0fb2b5dd2f01ed5dd9684d11ca0, lines 24–45.
The accepted SeedPlace vocabulary avoids the duplicate old Place imports. -/

noncomputable section
namespace Conjectures.Bsd.SeedPlace

open NumberField

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

theorem prismLocalFrac (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1) :
    ∃ a b : 𝓞 K, ‖v a‖ = 1 ∧ (a : K) * x = b := by
  obtain ⟨a,ha,hb⟩ := weak_single v 1 (by simp)
    (fun w => 1 / (1 + ‖w x‖)) (fun _ => by positivity)
  have hclose : ‖v (a : K) - 1‖ < 1 := by
    have h := (ha v rfl).trans_le (div_le_self zero_le_one
      (le_add_of_nonneg_right (norm_nonneg (v x))))
    simpa only [map_one] using h
  have h1 : ‖v (a : K)‖ = 1 := by
    refine le_antisymm (finEmb_norm_le_one v a) ?_
    by_contra! h
    have hu := IsUltrametricDist.norm_add_le_max (1 - v (a : K)) (v (a : K))
    rw [sub_add_cancel, norm_one, norm_sub_rev] at hu
    exact (max_lt hclose h).not_ge hu
  have h2 (w : FinEmb K p) : ‖w ((a : K) * x)‖ ≤ 1 := by
    by_cases he : padAV w = padAV v
    · change padAV w _ ≤ _
      rw [he]
      change ‖v _‖ ≤ _
      rwa [map_mul,norm_mul,h1,one_mul]
    rw [map_mul,norm_mul]
    apply le_trans _ ((le_div_iff₀ (by positivity : 0 < 1 + ‖w x‖)).mp (hb w he).le)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  obtain ⟨z,hz,hi⟩ := clear_p _ h2
  refine ⟨(z : 𝓞 K) * a,⟨_,hi⟩, ?_, ?_⟩
  · change ‖v ((z : K) * (a : K))‖ = 1
    simp only [map_mul, norm_mul, map_intCast, hz, h1, mul_one]
  · change (z : K) * (a : K) * x = (z : K) * ((a : K) * x)
    exact mul_assoc ..

variable [IsGalois ℚ K]

theorem prismFrobPower (v : FinEmb K p) (k : ℕ) :
    ∀ x, ‖v x‖ ≤ 1 → ‖v ((frobeniusAt v ^ k) x) - v x ^ p.val ^ k‖ < 1 := by
  rw [← padAV_smul_pow _ _ _ (pow_ne_zero _ p.property.ne_zero)]
  intro x
  rw [← Ideal.Quotient.eq,map_pow]
  exact pad_frob_iter _ _ _

theorem prismCollideValue (v : FinEmb K p) {α : Type} {a b : Gal(K/ℚ) → α}
    {k : ℕ} (σ τ : Gal(K/ℚ))
    (hn : ∀ x : K, ‖v (τ x)‖ = ‖v (σ x)‖)
    (hr : ∀ x : K, ‖v (σ x)‖ ≤ 1 → ‖v (τ x) - v (σ x) ^ (p.val ^ k)‖ < 1)
    (cb : ∀ g ψ, IsInertia v g → b (g*ψ) = b ψ)
    (e : ∀ ψ, a ψ = b (frobeniusAt v ^ k * ψ)) :
    a σ = b τ := by
  have m : IsInertia v (frobeniusAt v ^ k * σ * τ⁻¹) := by
    intro x hx
    let y := τ.symm x
    have t : τ y = x := by simp [y]
    have l : ‖v (σ y)‖ ≤ 1 := by rwa [← hn y, t]
    have r := hr y l
    rw [t,norm_sub_rev] at r
    change ‖v ((frobeniusAt v ^ k) (σ y)) - v x‖ < 1
    rw [← sub_add_sub_cancel _ (v (σ y) ^ p.val ^ k)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt (prismFrobPower v k _ l) r)
  rw [e, ← cb _ τ m, inv_mul_cancel_right]

end Conjectures.Bsd.SeedPlace
