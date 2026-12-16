module

public import EHP.CoupledSliceDeficit
public import EHP.SectorGridDeficit

@[expose] public section
noncomputable section
open Polynomial Complex Set
open scoped ENNReal

namespace EHP

/-- Lower bounds for the number of opposite heights that lose intersections.
The first flag certifies both signs and the second certifies at least one sign. -/
structure HeightPairCertificate (p : ℂ[X]) (θ h : ℝ) (both one : Bool) : Prop where
  two : both = true → missingSlicePair p θ h = 1 ∧ missingSlicePair p θ (-h) = 1
  someSign : one = true → missingSlicePair p θ h = 1 ∨ missingSlicePair p θ (-h) = 1

theorem HeightPairCertificate.combine {p : ℂ[X]} {θ h : ℝ} {b₁ o₁ b₂ o₂ : Bool}
    (c₁ : HeightPairCertificate p θ h b₁ o₁) (c₂ : HeightPairCertificate p θ h b₂ o₂) :
    HeightPairCertificate p θ h (b₁ || b₂) (o₁ || o₂) := by
  constructor
  · intro he
    exact (Bool.or_eq_true_iff.mp he).elim c₁.two c₂.two
  · intro he
    exact (Bool.or_eq_true_iff.mp he).elim c₁.someSign c₂.someSign

theorem HeightPairCertificate.count_le {p : ℂ[X]} {θ h : ℝ} {b o : Bool}
    (c : HeightPairCertificate p θ h b o) :
    ((b.toNat + o.toNat : ℕ) : ℝ≥0∞) ≤ missingSlicePair p θ h + missingSlicePair p θ (-h) := by
  cases b <;> cases o
  · simp
  · rcases c.someSign rfl with h₁ | h₂
    · simp [h₁]
    · simp [h₂]
  · obtain ⟨h₁,h₂⟩ := c.two rfl
    norm_num [h₁,h₂]
  · obtain ⟨h₁,h₂⟩ := c.two rfl
    norm_num [h₁,h₂]

/-- A nonsplit derivative at a height is a certificate for the original slice.
Each sign and each derivative may be certified by a different test. -/
theorem heightPairCertificate_of_hasse {p : ℂ[X]} {d : ℕ} (hd : d+2 ≤ p.natDegree)
    (θ h : ℝ) (b o : Bool)
    (two : b = true → ∀ t ∈ ({h,-h} : Set ℝ),
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) t).Splits)
    (one : o = true → ∃ t ∈ ({h,-h} : Set ℝ),
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) t).Splits) :
    HeightPairCertificate p θ h b o := by
  have hit (t : ℝ) (ht : ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) t).Splits) :=
    missingSlicePair_of_nonsplit p θ t ⟨d,hd,ht⟩
  constructor
  · intro yes
    exact ⟨hit _ (two yes _ (by simp)), hit _ (two yes _ (by simp))⟩
  · intro yes
    obtain ⟨t,ht,hbad⟩ := one yes
    rcases Set.mem_insert_iff.mp ht with e | e
    · exact Or.inl (e ▸ hit t hbad)
    · exact Or.inr ((Set.mem_singleton_iff.mp e) ▸ hit t hbad)

/-- Bounds for the even and odd parts of the cubic discriminant.
The free parameter `anchor` selects a supporting line for a quadratic on [l,u].
The conclusion applies to both signs of any r in the stated magnitude range. -/
theorem paired_quadratic_bounds (e y r w E Y l u v V anchor : ℝ)
    (hE : E ≤ e) (hY : 0 ≤ Y) (hy : Y ≤ |y|)
    (hl : 0 ≤ l) (hr : l ≤ |r|) (hu : |r| ≤ u)
    (hv : 0 ≤ v) (hw : v ≤ |w|) (hV : |w| ≤ V) :
    E + min ((2*Y^2*anchor-V)*l) ((2*Y^2*anchor-V)*u) - (Y*anchor)^2 ≤
        e + (r*y)^2 - |r*w| ∧
    E + (l*Y)^2 + l*v ≤ e + (r*y)^2 + |r*w| := by
  have hy₂ : (|r| * Y)^2 ≤ (r*y)^2 := by
    rw [←sq_abs (r*y),abs_mul]
    gcongr
  have hl₂ : (l*Y)^2 ≤ (r*y)^2 := by
    refine le_trans ?_ hy₂
    gcongr
  have hmin : min ((2*Y^2*anchor-V)*l) ((2*Y^2*anchor-V)*u) ≤
      (2*Y^2*anchor-V) * |r| := by
    by_cases hc : 0 ≤ 2*Y^2*anchor-V
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hr hc)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hu (le_of_not_ge hc))
  have upper : |r*w| ≤ |r| * V := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have lower : l*v ≤ |r*w| := by rw [abs_mul]; exact mul_le_mul hr hw hv (abs_nonneg _)
  constructor
  · nlinarith only [hE,hmin,hy₂,upper,sq_nonneg (Y*(|r| - anchor))]
  · linarith only [hE,hl₂,lower]

/-- Two evaluations with opposite heights have the same even part and opposite
odd parts. In particular the magnitude of the projected cubic coefficient suffices. -/
theorem heightPairCertificate_of_cubic {p : ℂ[X]} (hp : p.Monic) (hn : 3 ≤ p.natDegree)
    (hc : IsCentered p) (θ h e w y r : ℝ) (b o : Bool)
    (plus : cubicLineTest p 1 θ h = e + (r*y)^2 + r*w)
    (minus : cubicLineTest p 1 θ (-h) = e + (r*y)^2 - r*w)
    (both : b = true → 0 < e + (r*y)^2 - |r*w|)
    (one : o = true → 0 < e + (r*y)^2 + |r*w|) :
    HeightPairCertificate p θ h b o := by
  have hit := missingSlicePair_of_cubicLineTest p hp hn hc θ
  constructor
  · intro yes
    constructor
    · apply hit
      rw [plus]
      linarith only [both yes,neg_abs_le (r*w)]
    · apply hit
      rw [minus]
      linarith only [both yes,le_abs_self (r*w)]
  · intro yes
    rcases le_total 0 (r*w) with hw | hw
    · left
      apply hit
      rw [plus]
      simpa only [abs_of_nonneg hw] using one yes
    · right
      apply hit
      rw [minus]
      simpa only [abs_of_nonpos hw,sub_eq_add_neg] using one yes

end EHP
