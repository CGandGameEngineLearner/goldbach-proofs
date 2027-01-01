import Orders
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {K : Type} [Field K] [TopologicalSpace K] {n r : ℕ} {A : Subgroup (MatGroup n K)}
    {S : StandardLevi A r}

def CharacterImage (S : StandardLevi A r) : Prop :=
  ∀ l : S.analytic.L, ∃ t : SplitPoints r (AlgebraicClosure K),
    ∀ c : RationalCharacter S.L,
      Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom (c.χ K (S.toLevi l)) =
        c.χ (AlgebraicClosure K) ⟨S.torus.t t,S.contained ⟨t,rfl⟩⟩

theorem character_order (img : CharacterImage S) (e : RealExponent S)
    (ord : Kˣ →* Multiplicative ℤ) (l : S.analytic.L) :
    ∃ z : Fin r → ℝ, ∀ i,
      ((ord ((e.char i).χ K (S.toLevi l))).toAdd : ℝ) = ∑ j, (e.weight i j : ℝ) * z j := by
  obtain ⟨u,hu⟩ := extend_order ord
  obtain ⟨t,ht⟩ := img l
  refine ⟨fun j => u (Additive.ofMul (t j)),fun i => ?_⟩
  rw [← hu,ht,e.restrict,weight_order]

theorem weight_sum_zero (e : RealExponent S)
    (hz : ∀ b, ∑ i, e.power i * (pairing (e.weight i) b : ℝ) = 0)
    (j : Fin r) : ∑ i, e.power i * (e.weight i j : ℝ) = 0 := by
  classical
  simpa [pairing,Pi.single_apply] using hz (Pi.single j 1)

theorem real_character_one (img : CharacterImage S) (e : RealExponent S)
    (hz : ∀ b, ∑ i, e.power i * (pairing (e.weight i) b : ℝ) = 0)
    {q : ℕ} (hq : 0 < q) {ord : Kˣ →* Multiplicative ℤ} {χ : S.analytic.L →* ℂˣ}
    (h : e.represents q ord χ) (l : S.analytic.L) : (χ l : ℂ) = 1 := by
  obtain ⟨z,he⟩ := character_order img e ord l
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : ∑ i, -e.power i * ((ord ((e.char i).χ K (S.toLevi l))).toAdd : ℝ) = 0 := by
    simp only [he,Finset.mul_sum,← mul_assoc,neg_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_neg_distrib,← Finset.sum_mul,weight_sum_zero e hz,zero_mul,neg_zero]
  rw [h l,← Real.rpow_sum_of_pos hp,hs,Real.rpow_zero,Complex.ofReal_one]
