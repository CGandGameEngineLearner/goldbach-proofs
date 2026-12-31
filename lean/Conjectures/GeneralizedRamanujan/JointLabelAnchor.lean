import Mathlib
import Conjectures.GeneralizedRamanujan.CentralDegreeMatch
import Conjectures.GeneralizedRamanujan.InertiaFrobeniusMatch

open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.Integration
open Conjectures.GeneralizedRamanujan

private theorem anchor_comp {G : Type} [Group G] (a b x : G) :
    (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group

private theorem anchor_cancel {G : Type} [Group G] (a x : G) :
    a⁻¹ * (a * x * a⁻¹) * (a⁻¹)⁻¹ = x := by group

private theorem anchor_central {G : Type} [Group G] {c a : G} (h : Commute c a) (x : G) :
    a * (c * x) * a⁻¹ = c * (a * x * a⁻¹) := by
  rw [← mul_assoc a, ← h.eq, mul_assoc c a, mul_assoc]

theorem Conjectures.GeneralizedRamanujan.JointLabelAnchor : (by
  classical
  exact ∀ (F V : Type) [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame (Field.absoluteGaloisGroup F) V) (v : ResearchSupport.Defs.Ramanujan.C3.Place F)
    (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (z : B.G), z.val ∈ B.J → (∀ a : B.G, Commute z a) →
    ∀ (I J : Type) (i₀ : I) (j₀ : J)
      (s : I → ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (t₀ : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ)
      (P : I → ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p))
      (Q : J → ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)),
    (∀ i, ResearchSupport.Defs.Ramanujan.C3.WDRestriction (s i) p t₀ (P i)) →
    ((∀ i j, ∀ t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ,
        ResearchSupport.Defs.Ramanujan.C3.TwistedMatch (s i) p t z.val (fun a => ((Q j).r a).val) (Q j).N) ↔
     ((∀ t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ,
        ResearchSupport.Defs.Ramanujan.C3.TwistedMatch (s i₀) p t z.val (fun a => ((Q j₀).r a).val) (Q j₀).N) ∧
      (∀ j, ResearchSupport.Defs.Ramanujan.C3.Matches (Q j) (Q j₀)) ∧
      (∀ i, ∃ g : B.G, g.val ∈ B.J ∧
        g * (show B.G from (P i).r p.geometricFrob) * g⁻¹ = (P i₀).r p.geometricFrob ∧
        ∀ a, g * (s i).inertiaRep p a * g⁻¹ = (s i₀).inertiaRep p a)))) := by
  intro F V _ _ _ _ ℓ _ ι B v p z hz hc I J i₀ j₀ s t₀ P Q hp
  constructor
  · intro h
    have fixed (i : I) (j : J) : ∃ g : B.G, g.val ∈ B.J ∧
        (∀ w, g * (show B.G from (P i).r w) * g⁻¹ =
          z ^ (p.frame.degree w).toAdd * (show B.G from (Q j).r w)) ∧
        conjMap g.val (P i).N = (Q j).N := by
      obtain ⟨R,⟨hr,hm⟩,_⟩ := (CentralDegreeMatch F V ℓ ι B v p (s i) t₀ (Q j) z hz hc).mpr (h i j t₀)
      have e := same_restriction (s i) p t₀ (P i) R hr (hp i)
      subst R
      exact hm
    obtain ⟨a,ha,ar,an⟩ := fixed i₀ j₀
    refine ⟨h i₀ j₀,?_,?_⟩
    · intro j
      obtain ⟨b,hb,br,bn⟩ := fixed i₀ j
      let k : B.G := a * b⁻¹
      refine ⟨k,B.J.mul_mem ha (B.J.inv_mem hb),?_,?_⟩
      · intro w
        change k * (show B.G from (Q j).r w) * k⁻¹ = (Q j₀).r w
        apply mul_left_cancel (a := z ^ (p.frame.degree w).toAdd)
        rw [← anchor_central ((hc k).zpow_left _), ← br w, ← ar w]
        unfold k
        rw [anchor_comp,anchor_cancel]
      · change conjMap (a.val * b.val⁻¹) (Q j).N = _
        rw [← ResearchSupport.Defs.Ramanujan.Integration.conj_mul,← bn,conjugate_cancel,an]
    · intro i
      obtain ⟨b,hb,br,bn⟩ := fixed i j₀
      have hk : (a⁻¹ * b : B.G).val ∈ B.J := B.J.mul_mem (B.J.inv_mem ha) hb
      refine ⟨a⁻¹ * b,hk,?_⟩
      apply (InertiaFrobeniusMatch F V ℓ ι B v p (s i) (s i₀) t₀ (P i) (P i₀) _ (hp i) (hp i₀) hk).mp
      constructor
      · intro w
        rw [anchor_comp,br w,← ar w,anchor_cancel]
      · change conjMap (a.val⁻¹ * b.val) (P i).N = _
        rw [← ResearchSupport.Defs.Ramanujan.Integration.conj_mul,bn,← an,conjugate_cancel]
  · rintro ⟨ht,hq,hs⟩ i j t
    obtain ⟨g,hg,gf,gi⟩ := hs i
    obtain ⟨k,hk,kr,kn⟩ := hq j
    obtain ⟨u,hu,uf,n,h2,hn,ua⟩ := ht t
    let b : B.G := k
    have br (w : p.weil) : b * (show B.G from (Q j).r w) * b⁻¹ = (Q j₀).r w := kr w
    have bn : conjMap b.val (Q j).N = (Q j₀).N := kn
    refine ⟨g⁻¹ * (u * b),B.J.mul_mem (B.J.inv_mem hg) (B.J.mul_mem hu hk),?_,n,h2,?_,?_⟩
    · have e : conjMap b.val (z.val * ((Q j).r p.geometricFrob).val).val =
          (z.val * ((Q j₀).r p.geometricFrob).val).val := by
        apply congrArg (fun x : B.G => x.val.val) (show b * (z * (show B.G from (Q j).r p.geometricFrob)) * b⁻¹ =
          z * (show B.G from (Q j₀).r p.geometricFrob) by rw [anchor_central (hc b),br])
      have eg : conjMap g.val ((P i).r p.geometricFrob).val.val =
          ((P i₀).r p.geometricFrob).val.val := congrArg (fun x : B.G => x.val.val) gf
      change FrobeniusPart (conjMap (g.val⁻¹ * (u.val * b.val)) _) _
      rw [← ResearchSupport.Defs.Ramanujan.Integration.conj_mul,
        ← ResearchSupport.Defs.Ramanujan.Integration.conj_mul,e,frobeniusUnique uf (hp i₀).1,← eg,conjugate_cancel]
      exact (hp i).1
    · apply conjugate_injective b.val
      rw [conjugate_power,bn,hn,map_zero]
    · intro x
      have eg : conjMap g.val ((s i).σ (p.toGlobal x.val)).val.val =
          ((s i₀).σ (p.toGlobal x.val)).val.val := congrArg (fun y : B.G => y.val.val) (gi x)
      have eb : conjMap b.val ((Q j).r x.val).val.val = ((Q j₀).r x.val).val.val :=
        congrArg (fun y : B.G => y.val.val) (br x.val)
      change _ = conjMap (g.val⁻¹ * (u.val * b.val)) _
      rw [← ResearchSupport.Defs.Ramanujan.Integration.conj_mul,
        ← ResearchSupport.Defs.Ramanujan.Integration.conj_mul,conjugate_product,eb,
        conjugate_truncated,bn,← ua x,← eg,conjugate_cancel]
