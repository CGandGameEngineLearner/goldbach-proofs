import GeometricPoint
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {K : Type} [Field K] [TopologicalSpace K] {n r : ℕ} {A : Subgroup (MatGroup n K)}
    {S : StandardLevi A r}


def PowerTorus (S : StandardLevi A r) : Prop :=
  ∀ l : S.analytic.L, ∃ (d : ℕ) (_ : 0 < d) (t : SplitPoints r (AlgebraicClosure K))
    (g : S.L.geom), g * geometricPoint S.L (S.toLevi l) ^ d * g⁻¹ =
      ⟨S.torus.t t,S.contained ⟨t,rfl⟩⟩

theorem power_order (img : PowerTorus S) (e : RealExponent S)
    (ord : Kˣ →* Multiplicative ℤ) (l : S.analytic.L) :
    ∃ z : Fin r → ℝ, ∀ i,
      ((ord ((e.char i).χ K (S.toLevi l))).toAdd : ℝ) = ∑ j, (e.weight i j : ℝ) * z j := by
  obtain ⟨u,hu⟩ := extend_order ord
  obtain ⟨d,hd,t,g,hg⟩ := img l
  refine ⟨fun j => u (Additive.ofMul (t j)) / d,fun i => ?_⟩
  have h := congrArg ((e.char i).χ (AlgebraicClosure K)) hg
  rw [map_mul,map_mul,map_pow,map_inv,mul_comm _ (_ ^ d),mul_assoc,mul_inv_cancel,
    mul_one,e.restrict,← geometric_character] at h
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← hu]
  simp only [← mul_div_assoc,← Finset.sum_div,← weight_order,← h,ofMul_pow,map_nsmul,
    nsmul_eq_mul]
  field_simp

theorem power_character_one (img : PowerTorus S) (e : RealExponent S)
    (hz : ∀ b, ∑ i, e.power i * (pairing (e.weight i) b : ℝ) = 0)
    {q : ℕ} (hq : 0 < q) {ord : Kˣ →* Multiplicative ℤ} {χ : S.analytic.L →* ℂˣ}
    (h : e.represents q ord χ) (l : S.analytic.L) : (χ l : ℂ) = 1 := by
  obtain ⟨z,he⟩ := power_order img e ord l
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : ∑ i, -e.power i * ((ord ((e.char i).χ K (S.toLevi l))).toAdd : ℝ) = 0 := by
    simp only [he,Finset.mul_sum,← mul_assoc,neg_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_neg_distrib,← Finset.sum_mul,weight_sum_zero e hz,zero_mul,neg_zero]
  rw [h l,← Real.rpow_sum_of_pos hp,hs,Real.rpow_zero,Complex.ofReal_one]
