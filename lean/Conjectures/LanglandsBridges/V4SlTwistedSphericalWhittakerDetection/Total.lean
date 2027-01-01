import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Defs

namespace TW

lemma detN {F : Type} [Field F] {n : ℕ} (u : G F n) (hu : N u) : u.val.det = 1 := by
  have h : u.val.IsUpperTriangular := fun {_ _} hij => hu.1 _ _ hij
  rw [Matrix.det_of_isUpperTriangular h]
  simp [hu.2]

theorem total {F : Type} [Field F] {n : ℕ} (O : ValuationSubring F) (ϖ : Fˣ)
    (hv : ∀ a : ℤ, ((ϖ ^ a : Fˣ) : F) ∈ O ↔ 0 ≤ a)
    (a b : Fin n → ℤ) (u k l : G F n) (hu : N u) (hk : K O k) (hl : K O l)
    (he : k * D ϖ a * l = u * D ϖ b) : tail a n = tail b n := by
  let δ : G F n →* Fˣ := Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) F →* F)
  have mem (g : G F n) (h : ∀ i j, g.val i j ∈ O) : ((δ g : Fˣ) : F) ∈ O := by
    let z : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨g.val i j,h i j⟩
    have e : O.subtype z.det = g.val.det := by rw [RingHom.map_det]; rfl
    change g.val.det ∈ O
    rw [← e]
    exact z.det.property
  have hD (x : Fin n → ℤ) : δ (D ϖ x) = ϖ ^ tail x n := by
    apply Units.ext
    change (Matrix.diagonal fun i => (↑(ϖ ^ x i) : F)).det = _
    rw [Matrix.det_diagonal]
    have e (s : Finset (Fin n)) : (∏ i ∈ s, (↑(ϖ ^ x i) : F)) =
        (↑(ϖ ^ (∑ i ∈ s, x i)) : F) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add,Units.val_mul,ih]
    rw [e]
    simp [tail]
  have hU : δ u = 1 := Units.ext (detN u hu)
  have e := congrArg δ he
  rw [map_mul,map_mul,map_mul,hD,hD,hU,one_mul] at e
  have h : ϖ ^ (tail b n - tail a n) = δ k * δ l := by
    rw [zpow_sub,← e,show δ k * ϖ ^ tail a n * δ l = δ k * δ l * ϖ ^ tail a n by ac_rfl, mul_inv_cancel_right]
  have h₁ : 0 ≤ tail b n - tail a n := by
    apply (hv _).mp
    rw [h,Units.val_mul]
    exact mul_mem (mem k fun i j => (hk i j).1) (mem l fun i j => (hl i j).1)
  have h₂ : 0 ≤ -(tail b n - tail a n) := by
    apply (hv _).mp
    rw [zpow_neg,h,mul_inv_rev,← map_inv,← map_inv,Units.val_mul]
    exact mul_mem (mem l⁻¹ fun i j => (hl i j).2) (mem k⁻¹ fun i j => (hk i j).2)
  omega

end TW
