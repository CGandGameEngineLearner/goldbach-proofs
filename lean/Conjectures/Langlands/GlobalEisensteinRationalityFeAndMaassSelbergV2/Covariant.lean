import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Integration

/- Inlined from the local atk_lang_v2_p1W/Covariance.lean. -/
namespace ConstantTerm
open AdelicHN GlobalSeries Unfold StripMeasure MulAction
open scoped Classical
noncomputable section
variable {V : Type} [Group V] {H L : Subgroup V}

lemma reparam (e : V ≃* V) (he : L.map e.toMonoidHom = H)
    (f : V → ℂ) (h : ∀ l ∈ H, ∀ x, f (x*l) = f x) :
    (∑' j : V ⧸ H, f j.out) = ∑' i : V ⧸ L, f (e i.out) := by
  have test (v : V) : e v ∈ H ↔ v ∈ L := by
    rw [← he]
    exact ⟨fun ⟨u,hu,eq⟩ => e.injective eq ▸ hu,fun hv => ⟨v,hv,rfl⟩⟩
  let d : (V ⧸ L) ≃ (V ⧸ H) := Quotient.congr e.toEquiv (by
    intro x y
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply]
    change x⁻¹*y ∈ L ↔ (e x)⁻¹*e y ∈ H
    rw [← map_inv,← map_mul,test])
  rw [← d.tsum_eq (fun i => f i.out)]
  apply tsum_congr
  intro i
  have hdi : d i = QuotientGroup.mk (e i.out) :=
    (congrArg d (QuotientGroup.out_eq' i)).symm
  rw [hdi,periodic H h]

variable {A F : Type} [CommRing A] [Field F] {φ : F →+* A} {m : ℕ}
  {K : Subgroup (Big m A)} {f f' : Big m A → ℂ}

lemma sum_transport (hf : Seed φ K f)
    (a b : GlobalSeries.H m A) (c : ℂ) (hm : ∀ x, f (pair b a * x) = c * f' x) (g : Big m A) :
    (∑' i, seriesN K f (pair a b * g) i) = c * ∑' i, seriesN K f' g i := by
  let u := pair a b
  let N := Mid A m
  let L := lattice K N g
  let L' := lattice K N (u*g)
  have hu : u ∈ Para m A := levi_le (pair_mem a b)
  let e := action radical_normal hu
  let F : N → ℂ := fun x => f (weyl m A * (x.val * (u*g)))
  have per (l : N) (hl : l ∈ L') (x : N) : F (x*l) = F x := by
    change f (weyl m A * (x.val*l.val*(u*g))) = _
    rw [show weyl m A * (x.val*l.val*(u*g)) = weyl m A * (x.val*(u*g)) * ((u*g)⁻¹*l.val*(u*g)) by group,
      hf.right _ (lattice_mem.mp hl)]
  change (∑' i : N ⧸ L', F i.out) = _
  rw [reparam e (move_lattice (K := K) radical_normal hu g).symm F per,← tsum_mul_left]
  apply tsum_congr
  intro i
  change f (weyl m A * (u*i.out.val*u⁻¹ * (u*g))) = c * f' (weyl m A * (i.out.val*g))
  rw [show weyl m A * (u*i.out.val*u⁻¹ * (u*g)) = weyl m A * u * (i.out.val*g) by group]
  rw [show weyl m A * u = pair b a * weyl m A from weyl_pair a b,mul_assoc,hm]

theorem covariance (hf : Seed φ K f) (hf' : Seed φ K f')
    (hΓ : ∀ x : Big m A ⧸ K, Finite (stabilizer (rationals φ (m+m)) x))
    (hJ : ∀ g, Finite (J (rationals φ (m+m)) K (Mid A m) g))
    (a b : GlobalSeries.H m A) (c d : ℂ)
    (hm : ∀ x, f (pair b a * x) = c * f' x) (g : Big m A)
    (hd : massN φ K (pair a b * g) = d * massN φ K g) :
    openTerm φ K f (pair a b * g) = (d*c) * openTerm φ K f' g := by
  rw [(open_integral hf hΓ _).1,(open_integral hf' hΓ g).1,hd,sum_transport hf a b c hm]
  ring

theorem rational_invariant (hf : Seed φ K f)
    (hΓ : ∀ x : Big m A ⧸ K, Finite (stabilizer (rationals φ (m+m)) x))
    (hJ : ∀ g, Finite (J (rationals φ (m+m)) K (Mid A m) g))
    (p : Big m A) (hp : p ∈ Levi m A ⊓ rationals φ (m+m)) (g : Big m A) :
    openTerm φ K f (p*g) = openTerm φ K f g := by
  obtain ⟨a,b,e⟩ := levi_split hp.1
  have hr : pair b a ∈ rationals φ (m+m) := by
    have h := Subgroup.mul_mem _ (Subgroup.mul_mem _ (weyl_rat (φ := φ) (m := m)) hp.2) weyl_rat
    rw [e,weyl_pair,mul_assoc,weyl_sq,mul_one] at h
    exact h
  have H := covariance hf hf hΓ hJ a b 1 1
    (fun x => by rw [one_mul,hf.left _ ⟨levi_le (pair_mem _ _),hr⟩]) g
    (by rw [one_mul,← e]; exact move_density radical_normal (levi_le hp.1) hp.2 g)
  rwa [← e,one_mul,one_mul] at H

end
end ConstantTerm
