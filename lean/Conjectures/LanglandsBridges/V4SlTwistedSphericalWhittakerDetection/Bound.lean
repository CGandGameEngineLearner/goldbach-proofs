import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Tri
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Minor
namespace TW
variable {F : Type} [Field F] {n : ℕ}
theorem bound (O : ValuationSubring F) (ϖ : Fˣ)
    (hv : ∀ a : ℤ, ((ϖ ^ a : Fˣ) : F) ∈ O ↔ 0 ≤ a)
    (a b : Fin n → ℤ) (ha : Antitone a) (u k l : G F n) (hu : N u) (hk : K O k)
    (hl : K O l) (he : k * D ϖ a * l = u * D ϖ b) :
    (∀ r, r ≤ n → tail a r ≤ tail b r) ∧
    (b = a → ∀ i j : Fin n, i.val + 1 = j.val → u.val i j ∈ O) := by
  have hh (r : ℕ) (hr : r ≤ n) (I : Fin r → Fin n)
      (hI : ∀ i : Fin r, 0 < i.val → I i = lastIdx hr i) :
      (∏ i : Fin r, u.val (I i) (lastIdx hr i)) * (↑(ϖ ^ tail b r) : F) /
        (↑(ϖ ^ tail a r) : F) ∈ O := by
    have h := minor O ϖ hv a ha k.val l.val (fun i j => (hk i j).1)
      (fun i j => (hl i j).1) r hr I (lastIdx hr)
    have hm : k.val * (D ϖ a).val * l.val = u.val * (D ϖ b).val := congrArg Units.val he
    rw [hm, tailDet ϖ b u hu hr I hI] at h
    exact h
  constructor
  · intro r hr
    have h := hh r hr (lastIdx hr) (fun _ _ => rfl)
    simp only [hu.2, Finset.prod_const_one, one_mul] at h
    apply sub_nonneg.mp
    apply (hv _).mp
    rw [zpow_sub, ← div_eq_mul_inv, Units.val_div_eq_div_val]
    exact h
  · intro e i j hij
    subst b
    let r := n - j.val
    have hr : r ≤ n := by omega
    let z : Fin r := ⟨0, by omega⟩
    let I : Fin r → Fin n := fun t => if t = z then i else lastIdx hr t
    have hI (t : Fin r) (ht : t ≠ z) : I t = lastIdx hr t := if_neg ht
    have h := hh r hr I (fun t ht => hI t (by intro e; subst t; exact (Nat.lt_irrefl 0 ht)))
    have hJ : lastIdx hr z = j := by
      apply Fin.ext
      simp only [lastIdx, z, r]
      omega
    have hi : I z = i := if_pos rfl
    rw [mul_div_cancel_right₀ _ (Units.ne_zero _), Finset.prod_eq_single z, hi, hJ] at h
    · exact h
    · intro t _ ht
      rw [hI t ht, hu.2]
    · simp
end TW
