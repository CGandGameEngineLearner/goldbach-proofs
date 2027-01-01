import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Normal
import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Input
import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Perm
import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Uniq
import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Count
import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Eigen

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues : (by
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
    (∀ z, ∃! f, spherical z f) ∧
    ∀ r : ℕ, r ≤ n → ∃ R : Finset G,
      (∀ g, g ∈ R ↔ ∃ S ∈ sets r, cell S g) ∧
      (∀ S ∈ sets r, ∀ t ∈ R, ∃ a b : G, K a ∧ K b ∧ t.val = a.val * D S * b.val) ∧
      (∀ S ∈ sets r, ∀ g : G,
        Iff (∃ a b : G, K a ∧ K b ∧ g.val = a.val * D S * b.val)
          (∃! t : G, t ∈ R ∧ K (t⁻¹ * g))) ∧
      (∀ S ∈ sets r, (R.filter (cell S)).card =
        T.card ^ (∑ i ∈ S, ((Finset.univ : Finset (Fin n)).filter (fun j => i < j ∧ j ∉ S)).card)) ∧
      ∀ z f, spherical z f → ∀ g : G,
        (∑ t ∈ R, f (g * t)) =
          (s : ℂ) ^ (r * (n-r)) * (∑ S ∈ sets r, ∏ i ∈ S, (z i : ℂ)) * f g) := by
  classical
  intro F _ O p ord T s n G K upper D sets cell weight spherical hn hp hop hmul hmem hT hrep hs hcard
  have v : Glc.Disc O p ord T := ⟨hp,hop,hmul,hmem,hT,hrep⟩
  have hex : ∀ z, ∃! f, spherical z f := fun z => v.sphere z s hs
  refine ⟨hex,?_⟩
  intro r hr
  obtain ⟨R,hR,hcount⟩ := Glc.count (n := n) v r
  have hd : ∀ S ∈ sets r, ∀ t ∈ R, ∃ a b : G, Glc.K O a ∧ Glc.K O b ∧
      t.val = a.val * Glc.diag p S * b.val := by
    intro S hS t ht
    obtain ⟨U,hU,hc⟩ := (hR t).mp ht
    have hsu : S.card = U.card := (Finset.mem_powersetCard.mp hS).2.trans
      (Finset.mem_powersetCard.mp hU).2.symm
    obtain ⟨a,b,ha,hb,hab⟩ := Glc.permDiag (O := O) p hsu
    obtain ⟨u,hu,he⟩ := v.fromCell hc
    refine ⟨u*a,b,hu.mul ha,hb,?_⟩
    simp only [he,hab,Units.val_mul,mul_assoc]
  have hq : ∀ S ∈ sets r, ∀ g : G,
      Iff (∃ a b : G, Glc.K O a ∧ Glc.K O b ∧ g.val = a.val * Glc.diag p S * b.val)
        (∃! t : G, t ∈ R ∧ Glc.K O (t⁻¹ * g)) := by
    intro S hS g
    constructor
    · rintro ⟨a,b,ha,hb,hg⟩
      obtain ⟨hi,hi',hdet⟩ := v.input a b ha hb S g hg
      obtain ⟨U,hu,t,ht,hk⟩ := v.normal hi hi'
      have hU : U.card = S.card := by exact_mod_cast hu.symm.trans hdet
      refine ⟨t,⟨(hR t).mpr ⟨U,Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,hU.trans (Finset.mem_powersetCard.mp hS).2⟩,ht⟩,hk⟩,?_⟩
      rintro y ⟨hy,hyk⟩
      obtain ⟨V,_,hyc⟩ := (hR y).mp hy
      apply v.uniqueCell hyc ht
      simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using hyk.mul hk.rev
    · rintro ⟨t,⟨ht,hk⟩,_⟩
      obtain ⟨a,b,ha,hb,he⟩ := hd S hS t ht
      refine ⟨a,b*(t⁻¹*g),ha,hb.mul hk,?_⟩
      rw [Units.val_mul b,← mul_assoc,← he,← Units.val_mul,mul_inv_cancel_left]
  refine ⟨R,hR,hd,hq,?_⟩
  have both {A B : Prop} (f : A → B) (a : A) : A ∧ B := ⟨a,f a⟩
  refine both (GC.eigen F O p ord T s n hn hp hop hmul hmem hT hrep hs hcard hex r hr R hR hd hq) ?_
  intro S hS
  refine Eq.trans ?_ (hcount S hS)
  apply congrArg Finset.card
  ext y
  rw [Finset.mem_filter,Finset.mem_filter]
  rfl
