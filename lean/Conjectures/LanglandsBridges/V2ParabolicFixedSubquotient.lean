import Mathlib

theorem Conjectures.LanglandsBridges.V2ParabolicFixedSubquotient : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
      (P K N : Subgroup G) (τ : Representation k P V)
      (U B : Submodule k (G → V)) (h : G → V),
      (∀ g : G, ∃ p : P, ∃ u : K, g = p.val * u.val) →
      (∀ u ∈ K, ∀ n ∈ N, u⁻¹ * n * u ∈ N) →
      B ≤ U → h ∈ U → h ∉ B →
      (∀ f ∈ U, ∀ p : P, ∀ g : G, f (p.val * g) = τ p (f g)) →
      let R := fun n : N => fun g : G => h (g*n.val)
      (Set.range R).Finite → (∀ n, R n - h ∈ B) →
      ∃ v : V, v ≠ 0 ∧ ∀ p : P, p.val ∈ N → τ p v = v) := by
  classical
  intro k G V _ _ _ _ _ P K N τ U B h hG hN hBU hhU hhB hU R hfin hR
  let F := hfin.toFinset
  have hF : ∀ f, f ∈ F ↔ ∃ n, R n = f := fun f => by rw [Set.Finite.mem_toFinset]; rfl
  let s : G → V := ∑ f ∈ F, f
  have hs : ∀ g, s g = ∑ f ∈ F, f g := fun g => Finset.sum_apply _ _ _
  have hRU : ∀ f ∈ F, f - h ∈ B := by
    intro f hf
    obtain ⟨n, rfl⟩ := (hF f).mp hf
    exact hR n
  have hcard : (F.card : k) ≠ 0 := by
    have : F.Nonempty := ⟨R 1, (hF _).mpr ⟨1, rfl⟩⟩
    exact Nat.cast_ne_zero.mpr this.card_pos.ne'
  have hsh : s - (F.card : k) • h ∈ B := by
    have e : s - (F.card : k) • h = ∑ f ∈ F, (f - h) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [e]; exact B.sum_mem hRU
  have hsU : s ∈ U := U.sum_mem fun f hf => by
    have := U.add_mem (hBU (hRU f hf)) hhU
    rwa [sub_add_cancel] at this
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at hsh
    have h1 := B.smul_mem (F.card : k)⁻¹ (B.neg_mem hsh)
    rw [neg_neg, smul_smul, inv_mul_cancel₀ hcard, one_smul] at h1
    exact hhB h1
  have hinv : ∀ n ∈ N, ∀ g, s (g * n) = s g := by
    intro n hn g
    rw [hs, hs]
    refine Finset.sum_bij' (fun f _ => fun x => f (x * n)) (fun f _ => fun x => f (x * n⁻¹)) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨m, rfl⟩ := (hF f).mp hf
      refine (hF _).mpr ⟨⟨n, hn⟩ * m, funext fun x => ?_⟩
      change h (x * (n * m.val)) = h (x * n * m.val)
      rw [mul_assoc]
    · intro f hf
      obtain ⟨m, rfl⟩ := (hF f).mp hf
      refine (hF _).mpr ⟨⟨n, hn⟩⁻¹ * m, funext fun x => ?_⟩
      change h (x * (n⁻¹ * m.val)) = h (x * n⁻¹ * m.val)
      rw [mul_assoc]
    · intro f _; funext x; exact congrArg f (inv_mul_cancel_right x n)
    · intro f _; funext x; exact congrArg f (mul_inv_cancel_right x n)
    · intro f _; rfl
  obtain ⟨g, hg⟩ : ∃ g, s g ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hs0 (funext hno)
  obtain ⟨p, u, rfl⟩ := hG g
  refine ⟨s u.val, fun h0 => hg (by rw [hU s hsU, h0, map_zero]), fun p' hp' => ?_⟩
  rw [← hU s hsU, ← hinv _ (hN u.val u.2 p'.val hp') u.val]
  congr 1
  group
