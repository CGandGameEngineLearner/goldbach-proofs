import Conjectures.LanglandsBridges.DanusCuspSummandSimultaneity
import Conjectures.LanglandsBridges.DanusInducedSimpleRealization
import Conjectures.LanglandsBridges.DanusCentralCoindDescent

theorem AssembleCuspToInduction : (by
  classical
  exact
    ∀ (G V I D : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (E : D → Submodule ℂ V) (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ)
      (p : ∀ i, Fin (n i) → ↥P) (z : ↥P) (b : ℂ),
      let R := Representation.coind P.subtype τ
      IsOpen (J : Set G) → v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i l, (p i l).val⁻¹ * g i l ∈ J) →
      (∀ i, ∑ l, w i l • τ (p i l) v = c i • v) →
      (∀ a : G, Commute z.val a) → (∀ x, τ z x = b • x) →
      iSupIndep E → (∀ d a x, x ∈ E d → τ a x ∈ E d) →
      (∀ d x, x ∈ E d → x ≠ 0 →
        Submodule.span ℂ (Set.range (fun a => τ a x)) = E d) →
      v ∈ ⨆ d, E d →
      ∃ d, ∃ s : Representation.coindV P.subtype τ,
        Submodule.span ℂ (Set.range (fun a => τ a (s.val 1))) = E d ∧
        (∀ a, s.val a ∈ E d) ∧
        v - s.val 1 ∈ ⨆ l : {l // l ≠ d}, E l.val ∧
        s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ i, ∑ l, w i l • R (g i l) s = c i • s) ∧
      let U := Submodule.span ℂ (Set.range (fun a => R a s))
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = R a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ x, π z.val x = b • x) ∧
        ∀ i, ∑ l, w i l • π (g i l) v = c i • v) := by
  intro G V I D _ _ _ _ _ P J H τ E v n g w c p z b R ho hv hp hh hn hg hw hrep hsum hz hb hi hu hir hm
  obtain ⟨d,x,hx,hx0,hspan,hfix,he,hrest⟩ :=
    Conjectures.LanglandsBridges.DanusCuspSummandSimultaneity (↥P) V I D τ (J.comap P.subtype) E v n p w c hi hu hir hm hv hp hsum
  have hchange (i : I) (a : Fin (n i) → ↥P) (ha : ∀ l, (a l).val⁻¹ * g i l ∈ J) :
      ∑ l, w i l • τ (a l) x = c i • x := by
    rw [← he i]
    apply Finset.sum_congr rfl
    intro l _
    have hmem : (p i l)⁻¹ * a l ∈ J.comap P.subtype := by
      change (p i l).val⁻¹ * (a l).val ∈ J
      simpa [mul_assoc] using J.mul_mem (hrep i l) (J.inv_mem (ha l))
    have hact := congrArg (τ (p i l)) (hfix _ hmem)
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at hact
    rw [hact]
  obtain ⟨s,hs,hs0,hj,hsup,hconv,W,aw,mw,π,q,y,hq,hqg,hy,hy0,hl,hirr,hjy,hval⟩ :=
    Conjectures.LanglandsBridges.DanusInducedSimpleRealization G V I P J H τ x n g w c ho hx0 hfix hh hn hg hw hchange
  refine ⟨d,s,by rw [hs]; exact hspan,?_,by rw [hs]; exact hrest,hs0,hj,hconv,
    W,aw,mw,π,q,y,hq,hqg,hy,hy0,hl,hirr,hjy,?_,hval⟩
  · intro a
    by_cases h : s.val a = 0
    · rw [h]; exact (E d).zero_mem
    obtain ⟨r,j,rfl⟩ := hsup a h
    have ht : s.val (1 * j.val) = s.val 1 :=
      congrArg (fun u : Representation.coindV P.subtype τ => u.val 1) (hj _ j.property)
    rw [one_mul, hs] at ht
    have hc : s.val (r.val * j.val) = τ r (s.val j.val) := s.property r j.val
    rw [hc,ht]
    exact hu d r x hx
  · exact (Conjectures.LanglandsBridges.DanusCentralCoindDescent G V W P τ π z b _ q hz hb hq hqg).2
#print axioms AssembleCuspToInduction

#print axioms Conjectures.LanglandsBridges.DanusCuspSummandSimultaneity
#print axioms Conjectures.LanglandsBridges.DanusInducedSimpleRealization
#print axioms Conjectures.LanglandsBridges.DanusCentralCoindDescent
