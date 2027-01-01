import Mathlib
namespace DG

theorem lattice {G : Type} [Group G] (R : G → ℤ → Prop)
    (hadd : ∀ s t : G, ∀ u v : ℤ, R s u → R t v → R (s*t) (u+v))
    (hinv : ∀ s : G, ∀ u : ℤ, R s u → R s⁻¹ (-u))
    (hpos : ∃ n : ℕ, 0 < n ∧ ∃ s, R s n) :
    ∃ b : ℕ, 0 < b ∧ (∃ s, R s b) ∧ ∀ s z, R s z → (b : ℤ) ∣ z := by
  classical
  let b := Nat.find hpos
  obtain ⟨hb,t,ht⟩ := (show 0 < b ∧ ∃ s, R s b from Nat.find_spec hpos)
  have div (n : ℕ) : ∀ s, R s n → (b : ℤ) ∣ n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hs
      by_cases hn : n = 0
      · simp [hn]
      have le : b ≤ n := Nat.find_min' hpos ⟨Nat.pos_of_ne_zero hn,s,hs⟩
      have hh := hadd s t⁻¹ _ _ hs (hinv t _ ht)
      rw [← sub_eq_add_neg,← Nat.cast_sub le] at hh
      have h := ih (n-b) (by omega) _ hh
      rw [Nat.cast_sub le] at h
      simpa using dvd_add h (dvd_refl (b : ℤ))
  refine ⟨b,hb,⟨t,ht⟩,?_⟩
  intro s z hz
  rcases le_total 0 z with h|h
  · rw [← Int.toNat_of_nonneg h] at hz ⊢
    exact div _ _ hz
  · have eq := Int.toNat_of_nonneg (neg_nonneg.mpr h)
    have dh := div (-z).toNat s⁻¹ (by rw [eq]; exact hinv _ _ hz)
    rwa [eq,dvd_neg] at dh

theorem graph {G A : Type} [Group G] [Group A] (res : G →* A)
    (hi : Function.Injective res) (R : G → ℤ → Prop) (h0 : R 1 0)
    (hadd : ∀ s t : G, ∀ u v : ℤ, R s u → R t v → R (s*t) (u+v))
    (hinv : ∀ s : G, ∀ u : ℤ, R s u → R s⁻¹ (-u))
    (hz : ∀ n : ℕ, R 1 n → n = 0)
    (b : ℕ) (hb : 0 < b) :
    ∃ W : Subgroup (A × Multiplicative ℤ),
    let i := (MonoidHom.fst A (Multiplicative ℤ)).comp W.subtype
    let d := (MonoidHom.snd A (Multiplicative ℤ)).comp W.subtype
    let D := fun w => (d w).toAdd
    Function.Injective i ∧
    (∀ s : G, ∀ z : ℤ, R s (b * z) ↔ ∃ w : W, i w = res s ∧ D w = z) ∧
    (∀ w : W, ∃ s : G, i w = res s ∧ R s (b * D w)) := by
  classical
  let W : Subgroup (A × Multiplicative ℤ) :=
    { carrier := {p | ∃ s, p.1 = res s ∧ R s ((b : ℤ) * p.2.toAdd)}
      one_mem' := ⟨1,(map_one res).symm,by change R 1 ((b:ℤ)*0); simpa using h0⟩
      mul_mem' := by
        rintro x y ⟨s,hs,hu⟩ ⟨t,ht,hv⟩
        refine ⟨s*t,by rw [Prod.fst_mul,hs,ht,map_mul],?_⟩
        change R (s*t) ((b : ℤ) * (x.2.toAdd + y.2.toAdd))
        rw [mul_add]
        exact hadd s t _ _ hu hv
      inv_mem' := by
        rintro x ⟨s,hs,hu⟩
        refine ⟨s⁻¹,by rw [Prod.fst_inv,hs,map_inv],?_⟩
        change R s⁻¹ ((b : ℤ) * -x.2.toAdd)
        rw [mul_neg]
        exact hinv s _ hu }
  have zzero (z : ℤ) (h : R 1 z) : z = 0 := by
    rcases le_total 0 z with he|he
    · have := hz z.toNat (by rwa [Int.toNat_of_nonneg he])
      omega
    · have := hz (-z).toNat (by
        rw [Int.toNat_of_nonneg (neg_nonneg.mpr he)]
        simpa only [inv_one] using hinv _ _ h)
      omega
  have out (x : W) : ∃ s, x.val.1 = res s ∧ R s ((b : ℤ) * x.val.2.toAdd) := x.property
  refine ⟨W,?_,?_,out⟩
  · intro x y e
    change x.val.1 = y.val.1 at e
    obtain ⟨s,hs,hx⟩ := out x
    obtain ⟨t,ht,hy⟩ := out y
    have he : s = t := hi (hs.symm.trans (e.trans ht))
    subst t
    have hh := hadd _ _ _ _ hx (hinv _ _ hy)
    rw [mul_inv_cancel] at hh
    apply Subtype.ext
    apply Prod.ext e
    apply Multiplicative.toAdd.injective
    exact mul_left_cancel₀ (by omega : (b:ℤ) ≠ 0) (sub_eq_zero.mp (by
      rw [sub_eq_add_neg]; exact zzero _ hh))
  · intro s z
    constructor
    · intro h
      exact ⟨⟨(res s,Multiplicative.ofAdd z),s,rfl,h⟩,rfl,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨t,ht,h⟩ := out w
      have eq : t = s := hi (ht.symm.trans hw)
      subst t
      exact h
end DG
