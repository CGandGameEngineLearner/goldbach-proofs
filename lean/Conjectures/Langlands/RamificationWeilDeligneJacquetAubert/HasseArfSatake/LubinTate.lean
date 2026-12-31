
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Reciprocity


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

/-! A second route to Hasse–Arf. Use a Lubin–Tate cover of level N+1
(possibly composed with an unramified extension). The input is entirely
about **lower** subgroup orders upstairs and Herbrand functoriality.
It does not require interpolation of the reciprocity map. -/

namespace Filtration

variable {A G : Type*} [Group A] [Group G] [Finite A] [Finite G]

/-- The index in inertia on [qᵏ, qᵏ⁺¹) is #(O/πᵏ⁺¹)ˣ. -/
structure LubinTate (P : Filtration A) where
  q : ℕ
  depth : ℕ
  q_gt : 1 < q
  final : P.lower (q ^ depth) = ⊥
  orders : ∀ k < depth, ∀ i : ℕ, q^k ≤ i → i < q^(k+1) →
    (q^(k+1) - q^k) * Nat.card (P.lower i) = Nat.card (P.lower 0)

namespace LubinTate
variable {P : Filtration A} (D : P.LubinTate)

omit [Finite A] in
theorem width (k : ℕ) : D.q ^ k < D.q ^ (k+1) := by
  rw [pow_succ]
  exact lt_mul_of_one_lt_right (pow_pos (by have := D.q_gt; omega) _) D.q_gt

theorem slope_on {k i : ℕ} (hk : k < D.depth) (h₁ : D.q^k ≤ i) (h₂ : i < D.q^(k+1)) :
    P.slope i = 1 / (↑(D.q^(k+1) - D.q^k : ℕ) : ℚ) := by
  have ne : (↑(D.q^(k+1) - D.q^k : ℕ) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (D.width k))).ne'
  have ne' : (Nat.card (P.lower 0) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [slope, div_eq_div_iff ne' ne, one_mul, mul_comm]
  exact_mod_cast D.orders k hk i h₁ h₂

theorem endpoint (k : ℕ) (hk : k ≤ D.depth) : P.tick (D.q^k - 1) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := D.width k
    have hp : 1 ≤ D.q ^ k := Nat.pow_pos (lt_trans Nat.zero_lt_one D.q_gt)
    have ha : D.q^(k+1) - 1 = D.q^k - 1 + (D.q^(k+1) - D.q^k) := by omega
    have hn : (↑(D.q^(k+1) - D.q^k : ℕ) : ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)).ne'
    rw [ha, tick, Finset.sum_range_add, ← tick, ih (by omega), Nat.cast_succ]
    congr 1
    calc
      _ = ∑ _i ∈ Finset.range (D.q^(k+1) - D.q^k),
          1 / (↑(D.q^(k+1) - D.q^k : ℕ) : ℚ) := by
        refine Finset.sum_congr rfl fun i hi => D.slope_on hk ?_ ?_
        · omega
        · have := Finset.mem_range.mp hi
          omega
      _ = 1 := by simp [hn]

include D in
theorem upper_integrality : P.HasseArf := by
  intro v hv
  obtain ⟨i, rfl, hi⟩ := (P.jump_iff v).mp hv
  have hi' : i < D.q^D.depth := by
    by_contra! h
    exact hi.not_ge ((P.anti h).trans (D.final.trans_le bot_le))
  have ex : ∃ k : ℕ, i+1 ≤ D.q^k := ⟨_,hi'⟩
  let k := Nat.find ex
  have hk : k ≤ D.depth := Nat.find_min' ex hi'
  have hb : i+1 ≤ D.q^k := Nat.find_spec ex
  have he : i+1 = D.q^k := by
    apply hb.eq_or_lt.resolve_right
    intro h
    have hp : k ≠ 0 := by intro eq; rw [eq,pow_zero] at h; omega
    let j := k - 1
    have hj : j+1 = k := by omega
    have hmin : D.q^j ≤ i := by
      have hn := Nat.find_min ex (show j < k by omega)
      omega
    have h₁ := D.orders j (by omega) i hmin (by rw [hj]; omega)
    have h₂ := D.orders j (by omega) (i+1) (by omega) (by rwa [hj])
    exact hi.ne (Subgroup.eq_of_le_of_card_ge hi.le
      (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (D.width j)) (h₁.trans h₂.symm)).le)
  exact ⟨k, by simpa only [← he, Nat.add_sub_cancel] using D.endpoint k hk⟩

end LubinTate

/-- A quotient cannot acquire new upper jumps. -/
theorem descend {P : Filtration A} {F : Filtration G} (π : A →* G)
    (law : ∀ v : ℚ, 0 ≤ v → (P.upper v).map π = F.upper v)
    (upstairs : P.HasseArf) : F.HasseArf := by
  intro v hv
  apply upstairs
  refine ⟨hv.1, fun w hw eq => hv.2 _ hw ?_⟩
  rw [← law _ (hv.1.trans hw.le), ← law _ hv.1, eq]

theorem hasseArf_of_cover {P : Filtration A} {F : Filtration G}
    (D : P.LubinTate) (π : A →* G)
    (law : ∀ v : ℚ, 0 ≤ v → (P.upper v).map π = F.upper v) : F.HasseArf :=
  descend π law D.upper_integrality

end Filtration
end LanglandsGaloisGeo.HasseArfSatake
