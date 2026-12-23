import Mathlib
import Conjectures.Bsd.ClosureShaSeed01

theorem Conjectures.Bsd.ClosureShaProbAndDisjoint : (∀ {p q : OAI.NumberTheory.ShaFiniteness.TapeBits → Prop} {I J : Set ℕ}, OAI.NumberTheory.ShaFiniteness.Local p → DependsOn p I → DependsOn q J → Disjoint I J → OAI.NumberTheory.ShaFiniteness.prob (fun w => p w ∧ q w) = OAI.NumberTheory.ShaFiniteness.prob p * OAI.NumberTheory.ShaFiniteness.prob q) := by
  open OAI.NumberTheory.ShaFiniteness Filter Set Topology in
    intro p q I J _ hP hQ hd
    classical
    let U : Ultrafilter (Finset ℕ) := Ultrafilter.of atTop
    let A (r : TapeBits → Prop) (s : Finset ℕ) :=
      frac (fun x : s → Bool => r (truncBits x))
    have conv (r : TapeBits → Prop) : Tendsto (A r) U.toFilter (𝓝 (prob r)) := by
      have hh : (U.map (A r)).toFilter ≤ 𝓟 (Icc (0:ℝ) 1) := by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        refine mem_of_superset univ_mem (fun s _ => ?_)
        change A r s ∈ Icc (0:ℝ) 1
        dsimp [A, frac]
        refine ⟨by positivity, ?_⟩
        have ne : (0:ℝ) < Nat.card (s → Bool) := by exact_mod_cast (Nat.card_pos (α := s → Bool))
        rw [div_le_iff₀ ne, one_mul]
        exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      obtain ⟨b, _, hb⟩ := isCompact_Icc.ultrafilter_le_nhds _ hh
      rw [Ultrafilter.coe_map] at hb
      have ht : Tendsto (A r) U.toFilter (𝓝 b) := hb
      change Tendsto _ _ (𝓝 (limUnder U.toFilter (A r)))
      rwa [ht.limUnder_eq]
    suffices mul : A (fun x => p x ∧ q x) = fun s => A p s * A q s by
      apply Tendsto.limUnder_eq
      change Tendsto (A (fun x => p x ∧ q x)) U.toFilter _
      rw [mul]
      exact (conv p).mul (conv q)
    funext s
    let P (x : s → Bool) := p (truncBits x)
    let Q (x : s → Bool) := q (truncBits x)
    let t (x y : s → Bool) : s → Bool := fun i => if i.val ∈ J then y i else x i
    let swap : ((s → Bool) × (s → Bool)) → ((s → Bool) × (s → Bool)) :=
      fun z => (t z.1 z.2, t z.2 z.1)
    have invol : Function.Involutive swap := by
      rintro ⟨x,y⟩
      apply Prod.ext <;> funext i <;> by_cases h : i.val ∈ J <;> simp [swap, t, h]
    have eq (x y : s → Bool) : P (t x y) = P x ∧ Q (t x y) = Q y := by
      constructor
      · apply hP
        intro i hi
        have hn := Set.disjoint_left.mp hd hi
        by_cases h : i ∈ s <;> simp [truncBits, t, h, hn]
      · apply hQ
        intro i hi
        by_cases h : i ∈ s <;> simp [truncBits, t, h, hi]
    let e : {x // P x ∧ Q x} × (s → Bool) ≃ {x // P x} × {y // Q y} :=
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => P x ∧ Q x)).symm.trans
        ((Equiv.subtypeEquiv (invol.toPerm swap) (fun z => by
          change (P z.1 ∧ Q z.1) ↔ (P (t z.1 z.2) ∧ Q (t z.2 z.1))
          rw [(eq z.1 z.2).1, (eq z.2 z.1).2])).trans Equiv.subtypeProdEquivProd)
    have count := Nat.card_congr e
    rw [Nat.card_prod, Nat.card_prod] at count
    change (Nat.card {x // P x ∧ Q x} : ℝ) / Nat.card (s → Bool) =
      (Nat.card {x // P x} : ℝ) / Nat.card (s → Bool) *
      ((Nat.card {x // Q x} : ℝ) / Nat.card (s → Bool))
    have ne : (0:ℝ) < Nat.card (s → Bool) := by exact_mod_cast (Nat.card_pos (α := s → Bool))
    rw [div_mul_div_comm, ← Nat.cast_mul, ← count, Nat.cast_mul]
    field_simp
