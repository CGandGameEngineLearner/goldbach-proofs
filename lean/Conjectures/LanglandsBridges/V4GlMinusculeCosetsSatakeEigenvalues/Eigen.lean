import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.EigenCount
import Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa
namespace GC

private theorem reindex {G : Type} [Group G] (K : G → Prop) (R : Finset G) (k : G)
    (hk : K k) (hi : ∀ a, K a → K a⁻¹)
    (hp : ∀ a, K a → ∀ t ∈ R, ∃! x : G, x ∈ R ∧ K (x⁻¹ * (a*t)))
    (f : G → ℂ) (hf : ∀ g k', K k' → f (g*k') = f g) :
    (∑ t ∈ R, f (k*t)) = ∑ t ∈ R, f t := by
  choose p hm using fun t ht => (hp k hk t ht).exists
  choose q hn using fun t ht => (hp k⁻¹ (hi _ hk) t ht).exists
  apply Finset.sum_bij' p q (fun t ht => (hm t ht).1) (fun t ht => (hn t ht).1)
  · intro t ht
    apply (hp k⁻¹ (hi _ hk) _ (hm t ht).1).unique (hn _ _)
    refine ⟨ht,?_⟩
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hi _ (hm t ht).2
  · intro t ht
    apply (hp k hk _ (hn t ht).1).unique (hm _ _)
    refine ⟨ht,?_⟩
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hi _ (hn t ht).2
  · intro t ht
    simpa using hf (p t ht) _ (hm t ht).2

set_option maxHeartbeats 400000 in
theorem eigen : (by
  classical
  exact
    ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : F) (ord : F → ℤ)
      (T : Finset F) (s : ℝ) (n : ℕ),
    let G := (Matrix (Fin n) (Fin n) F)ˣ
    let K := fun k : G => ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
    let upper := fun b : G => ∀ i j, j < i → b.val i j = 0
    let D := fun S : Finset (Fin n) => Matrix.diagonal (fun i : Fin n => if i ∈ S then ϖ else 1)
    let sets := fun r : ℕ => (Finset.univ : Finset (Fin n)).powersetCard r
    let cell := fun (S : Finset (Fin n)) (g : G) =>
      (∀ i, g.val i i = if i ∈ S then ϖ else 1) ∧
      ∀ i j, i ≠ j → if i < j ∧ i ∈ S ∧ j ∉ S then g.val i j ∈ T else g.val i j = 0
    let weight := fun (z : Fin n → ℂˣ) (b : G) =>
      ∏ i : Fin n, ((s : ℂ) ^ (2 * (i.val : ℤ) + 1 - (n : ℤ)) * (z i : ℂ)) ^ ord (b.val i i)
    let spherical := fun (z : Fin n → ℂˣ) (f : G → ℂ) =>
      f 1 = 1 ∧ (∀ g k, K k → f (g*k) = f g) ∧
      ∀ b g, upper b → f (b*g) = weight z b * f g
    2 ≤ n → ϖ ≠ 0 → ord ϖ = 1 →
    (∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y) →
    (∀ x : F, x ≠ 0 → (x ∈ O ↔ 0 ≤ ord x)) →
    (∀ t ∈ T, t ∈ O) → (∀ x ∈ O, ∃! t : F, t ∈ T ∧ (x-t)/ϖ ∈ O) →
    0 < s → s^2 = (T.card : ℝ) →
    (∀ z, ∃! f, spherical z f) →
    ∀ r : ℕ, r ≤ n → ∀ R : Finset G,
      (∀ g, g ∈ R ↔ ∃ S ∈ sets r, cell S g) →
      (∀ S ∈ sets r, ∀ t ∈ R, ∃ a b : G, K a ∧ K b ∧ t.val = a.val * D S * b.val) →
      (∀ S ∈ sets r, ∀ g : G,
        Iff (∃ a b : G, K a ∧ K b ∧ g.val = a.val * D S * b.val)
          (∃! t : G, t ∈ R ∧ K (t⁻¹ * g))) →
      (∀ S ∈ sets r, (R.filter (cell S)).card =
        T.card ^ (∑ i ∈ S, ((Finset.univ : Finset (Fin n)).filter (fun j => i < j ∧ j ∉ S)).card)) →
      ∀ z f, spherical z f → ∀ g : G,
        (∑ t ∈ R, f (g * t)) =
          (s : ℂ) ^ (r * (n-r)) * (∑ S ∈ sets r, ∏ i ∈ S, (z i : ℂ)) * f g) := by
  classical
  intro F _ O ϖ ord T s n G K upper D sets cell weight spherical hn hϖ hord hmul hmem hT
    hrep hs hcard hex r hr R hR hd hq hc z f hf g
  have h1 : ord 1 = 0 := by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  have hp : ϖ ≠ 1 := by intro h; rw [h,h1] at hord; contradiction
  have hi (S S' : Finset (Fin n)) (t : G) (a : cell S t) (b : cell S' t) : S = S' := by
    ext i
    have h := (a.1 i).symm.trans (b.1 i)
    split_ifs at h <;> first | exact iff_of_true (by assumption) (by assumption)
                              | exact iff_of_false (by assumption) (by assumption)
                              | exact (hp h).elim
                              | exact (hp h.symm).elim
  have hsum : (∑ t ∈ R, f t) = ∑ S ∈ sets r, ∑ t ∈ R.filter (cell S), f t := by
    simp only [Finset.sum_filter]
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl ?_
    intro t ht
    obtain ⟨S,hS,hc⟩ := (hR t).mp ht
    rw [Finset.sum_eq_single_of_mem S hS, if_pos hc]
    intro S' _ hne
    exact if_neg (fun h => hne (hi S' S t h hc))
  have hval (S : Finset (Fin n)) (t : G) (h : cell S t) :
      f t = ∏ i ∈ S, ((s : ℂ) ^ (2 * (i.val : ℤ) + 1 - (n : ℤ)) * (z i : ℂ)) := by
    have hut : upper t := by
      intro i j hj
      simpa [not_lt.mpr hj.le] using h.2 i j hj.ne'
    have hft := hf.2.2 t 1 hut
    rw [mul_one,hf.1,mul_one] at hft
    rw [hft]
    unfold weight
    rw [← Finset.prod_subset (Finset.subset_univ S) (by
      intro i _ hnot
      rw [h.1,if_neg hnot,h1,zpow_zero])]
    exact Finset.prod_congr rfl fun i hi => by rw [h.1,if_pos hi,hord,zpow_one]
  have hcst : (∑ t ∈ R, f t) =
      (s : ℂ) ^ (r * (n-r)) * (∑ S ∈ sets r, ∏ i ∈ S, (z i : ℂ)) := by
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.sum_congr rfl (fun t ht => hval S t (Finset.mem_filter.mp ht).2),
      Finset.sum_const,nsmul_eq_mul,hc S hS]
    exact weightCount S (Finset.mem_powersetCard.mp hS).2 hr s
      (by exact_mod_cast hs.ne') T.card (by exact_mod_cast hcard) z
  have ki (a : G) (ha : K a) : K a⁻¹ := by
    intro i j
    rw [inv_inv]
    exact (ha i j).symm
  have km (a b : G) (ha : K a) (hb : K b) : K (a*b) := by
    intro i j
    rw [mul_inv_rev]
    constructor
    · rw [Units.val_mul, Matrix.mul_apply]
      exact O.sum_mem fun t _ => mul_mem (ha i t).1 (hb t j).1
    · rw [Units.val_mul, Matrix.mul_apply]
      exact O.sum_mem fun t _ => mul_mem (hb i t).2 (ha t j).2
  obtain ⟨S,hS⟩ : (sets r).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hr)
  have hperm (a : G) (ha : K a) (t : G) (ht : t ∈ R) :
      ∃! x : G, x ∈ R ∧ K (x⁻¹ * (a*t)) := by
    apply (hq S hS _).mp
    obtain ⟨x,y,hx,hy,he⟩ := hd S hS t ht
    refine ⟨a*x,y,km _ _ ha hx,hy,?_⟩
    rw [Units.val_mul,Units.val_mul,he,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  obtain ⟨b,k,hg,hb,_,hk,_⟩ :=
    (Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa F O n).1 g
  rw [hg,hf.2.1 b k hk]
  have hfb := hf.2.2 b 1 hb
  rw [mul_one,hf.1,mul_one] at hfb
  rw [hfb]
  simp_rw [mul_assoc b k, hf.2.2 b _ hb]
  rw [← Finset.mul_sum, reindex K R k hk ki hperm f hf.2.1,hcst,mul_comm]

end GC
