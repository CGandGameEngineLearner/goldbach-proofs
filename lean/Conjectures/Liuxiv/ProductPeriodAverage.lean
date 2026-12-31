import Conjectures.Liuxiv.UnipotentPeriodAverage

/-!
# Interchanging normalized periods on product quotients

Liu 2612.0205v1, p. 63, Type A. When a column Fourier coefficient
is averaged along an upper-right rectangle, one needs an exchange of
averages for a locally constant function with the two left rational
invariances. The two orders of averaging are normalized on the product.
No normality of either subgroup is required.
-/

noncomputable section
namespace Liuxiv.ProductPeriodAverage
open UnipotentPeriodAverage

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  (Γ : Subgroup G) (Δ : Subgroup H)
  (hG : UnipotentPeriodAverage.CompactExhaustion G) (hH : UnipotentPeriodAverage.CompactExhaustion H)

include hG hH in
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem exhaustion : UnipotentPeriodAverage.CompactExhaustion (G × H) := by
  intro C hc
  obtain ⟨K,ho,hk,hs⟩ := hG _ (hc.image continuous_fst)
  obtain ⟨L,ho',hl,hs'⟩ := hH _ (hc.image continuous_snd)
  exact ⟨K.prod L,ho.prod ho',hk.prod hl,fun p hp =>
    ⟨hs ⟨p,hp,rfl⟩,hs' ⟨p,hp,rfl⟩⟩⟩

section Compact
variable [CompactSpace (G ⧸ Γ)] [CompactSpace (H ⧸ Δ)]

include hG hH in
theorem representatives :
    ∃ K : Subgroup (G × H), IsCompact (K : Set (G × H)) ∧
      ∀ x, ∃ γ ∈ Γ.prod Δ, ∃ k : K, x = γ * k.val := by
  obtain ⟨K,hk,hs⟩ := compact_representatives Γ hG
  obtain ⟨L,hl,ht⟩ := compact_representatives Δ hH
  refine ⟨K.prod L,hk.prod hl,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨a,ha,u,rfl⟩ := hs x
  obtain ⟨b,hb,v,rfl⟩ := ht y
  exact ⟨(a,b),⟨ha,hb⟩,⟨(u.val,v.val),u.property,v.property⟩,rfl⟩

include hG hH in
theorem compact : CompactSpace ((G × H) ⧸ Γ.prod Δ) := by
  obtain ⟨K,hk,hs⟩ := representatives Γ Δ hG hH
  have he : (QuotientGroup.mk (s := Γ.prod Δ)) '' (K : Set (G × H)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a,ha,k,hx⟩ := hs x⁻¹
    have hx' : x = k.val⁻¹ * a⁻¹ := by
      simpa only [inv_inv,mul_inv_rev] using congrArg Inv.inv hx
    refine ⟨k.val⁻¹,K.inv_mem k.property,QuotientGroup.eq.mpr ?_⟩
    rw [hx',inv_mul_cancel_left]
    exact (Γ.prod Δ).inv_mem ha
  exact isCompact_univ_iff.mp (he ▸ hk.image (QuotientGroup.continuous_mk (N := Γ.prod Δ)))

end Compact

variable (f : G × H → ℂ) (hf : Smooth (Γ.prod Δ) f)

include hf in
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem swap_smooth : Smooth (Δ.prod Γ) (f ∘ Prod.swap) := by
  refine ⟨hf.1.comp_continuous continuous_swap,?_⟩
  intro a ha x
  exact hf.2 (a.2,a.1) ⟨ha.2,ha.1⟩ (x.2,x.1)

include hf in
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem right_smooth (x : G) : Smooth Δ (fun y => f (x,y)) := by
  refine ⟨hf.1.comp_continuous (continuous_const.prodMk continuous_id),?_⟩
  intro b hb y
  simpa using hf.2 (1,b) ⟨Γ.one_mem,hb⟩ (x,y)

include hf in
omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem left_smooth (y : H) : Smooth Γ (fun x => f (x,y)) :=
  right_smooth Δ Γ _ (swap_smooth Γ Δ f hf) y

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem smooth_iff : Smooth (Γ.prod Δ) f ↔ IsLocallyConstant f ∧
    (∀ a ∈ Γ, ∀ x y, f (a*x,y) = f (x,y)) ∧
    (∀ b ∈ Δ, ∀ x y, f (x,b*y) = f (x,y)) := by
  constructor
  · exact fun h => ⟨h.1,fun a ha x y => (left_smooth Γ Δ f h y).2 a ha x,
      fun b hb x y => (right_smooth Γ Δ f h x).2 b hb y⟩
  rintro ⟨hc,hl,hr⟩
  refine ⟨hc,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨x,y⟩
  exact (hl a ha x _).trans (hr b hb x y)

variable (M : (G → ℂ) → ℂ) (N : (H → ℂ) → ℂ) (hm : Normalized Γ M) (hn : Normalized Δ N)

def iterated (M : (G → ℂ) → ℂ) (N : (H → ℂ) → ℂ) (f : G × H → ℂ) : ℂ :=
  M (fun x => N (fun y => f (x,y)))

section Joint
variable [CompactSpace ((G × H) ⧸ Γ.prod Δ)]

include hf in
theorem family : IsLocallyConstant (fun x => fun y => f (x,y)) := by
  have hl := (translates_lc _ hf).comp_continuous
    (show Continuous (fun x : G => (x,(1 : H))) from continuous_id.prodMk continuous_const)
  have hv := hl.comp (fun u => fun y => u (1,y))
  simpa [Function.comp_def] using hv

include hf in
theorem mean_smooth : Smooth Γ (fun x => N (fun y => f (x,y))) := by
  refine ⟨(family Γ Δ f hf).comp N,?_⟩
  intro a ha x
  exact congrArg N (funext fun y => (left_smooth Γ Δ f hf y).2 a ha x)

include hm hn in
theorem normalized : Normalized (Γ.prod Δ) (iterated M N) where
  const c := by simp only [iterated,hn.const,hm.const]
  add f g hf hg := by
    unfold iterated
    simp_rw [fun x => hn.add _ _ (right_smooth Γ Δ f hf x) (right_smooth Γ Δ g hg x)]
    exact hm.add _ _ (mean_smooth Γ Δ f hf N) (mean_smooth Γ Δ g hg N)
  shift f hf a := by
    rcases a with ⟨a,b⟩
    unfold iterated
    change M (fun x => N (fun y => f (x*a,y*b))) = _
    simp_rw [fun x => hn.shift _ (right_smooth Γ Δ f hf (x*a)) b]
    exact hm.shift _ (mean_smooth Γ Δ f hf N) a

end Joint

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem flip (T : (H × G → ℂ) → ℂ) (ht : Normalized (Δ.prod Γ) T) :
    Normalized (Γ.prod Δ) (fun v => T (v ∘ Prod.swap)) where
  const := ht.const
  add f g hf hg := ht.add _ _ (swap_smooth Γ Δ f hf) (swap_smooth Γ Δ g hg)
  shift f hf a := ht.shift _ (swap_smooth Γ Δ f hf) a.swap

variable [CompactSpace (G ⧸ Γ)] [CompactSpace (H ⧸ Δ)]

include hG hH hm hn in
theorem reverse_normalized :
    Normalized (Γ.prod Δ) (fun v => iterated N M (v ∘ Prod.swap)) := by
  have := compact Δ Γ hH hG
  exact flip Γ Δ _ (normalized Δ Γ N M hn hm)

include hG hH hm hn hf in
theorem product_formula (P : (G × H → ℂ) → ℂ) (hp : Normalized (Γ.prod Δ) P) :
    P f = M (fun x => N (fun y => f (x,y))) := by
  have := compact Γ Δ hG hH
  exact Normalized.unique _ f (exhaustion hG hH) hf hp (normalized Γ Δ M N hm hn)

include hG hH hm hn hf in
theorem exchange :
    M (fun x => N (fun y => f (x,y))) = N (fun y => M (fun x => f (x,y))) := by
  exact (product_formula Γ Δ hG hH f hf M N hm hn _
    (reverse_normalized Γ Δ hG hH M N hm hn)).symm

include hG hH hm hn in
theorem fubini (u : G → H → ℂ)
    (hl : IsLocallyConstant fun p : G × H => u p.1 p.2)
    (ha : ∀ a ∈ Γ, ∀ x y, u (a*x) y = u x y)
    (hb : ∀ b ∈ Δ, ∀ x y, u x (b*y) = u x y) :
    M (fun x => N (u x)) = N (fun y => M (fun x => u x y)) :=
  exchange Γ Δ hG hH _ ((smooth_iff Γ Δ _).mpr ⟨hl,ha,hb⟩) M N hm hn

end Liuxiv.ProductPeriodAverage
