import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Det
namespace Glc
variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ} {T : Finset F} {n : ℕ}

theorem Disc.input (v : Disc O p ord T) (a b : G F n) (ha : K O a) (hb : K O b)
    (S : Finset (Fin n)) (g : G F n) (hg : g.val = a.val * diag p S * b.val) :
    Intg O g.val ∧ Intg O (p • (g⁻¹).val) ∧ ord g.val.det = S.card := by
  have hd (U : Finset (Fin n)) : Intg O (diag p U) := by
    intro i j
    unfold diag
    rw [Matrix.diagonal_apply]
    split
    · unfold idx
      split
      · exact v.pm
      · exact O.one_mem
    · exact O.zero_mem
  have hc : diag p S * diag p Sᶜ = p • (1 : Mat F n) := by
    unfold diag
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    by_cases h' : i = j
    · subst j
      by_cases h : i ∈ S <;> simp [idx,h]
    · simp [h']
  have hm : g.val * ((b⁻¹).val * diag p Sᶜ * (a⁻¹).val) = p • (1 : Mat F n) := by
    rw [hg, ← mul_assoc, ← mul_assoc, mul_assoc _ b.val, Units.mul_inv, mul_one,
      mul_assoc _ (diag p S), hc, Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.mul_inv]
  have hi : (b⁻¹).val * diag p Sᶜ * (a⁻¹).val = p • (g⁻¹).val := by
    have h := congrArg (fun x => (g⁻¹).val * x) hm
    rwa [← mul_assoc,Units.inv_mul,one_mul,Matrix.mul_smul,mul_one] at h
  refine ⟨by rw [hg]; exact mulI (mulI ha.val (hd S)) hb.val,
    hi ▸ mulI (mulI hb.rev.val (hd Sᶜ)) ha.rev.val,?_⟩
  have hn : (diag p S).det ≠ 0 := by
    intro h
    apply dnz g
    rw [hg,Matrix.det_mul,Matrix.det_mul,h,mul_zero,zero_mul]
  rw [hg,Matrix.det_mul,Matrix.det_mul,v.mul _ _ (mul_ne_zero (dnz a) hn) (dnz b),
    v.mul _ _ (dnz a) hn,v.dd,v.dk ha,v.dk hb,zero_add,add_zero]
end Glc