import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Means

namespace ConstantTerm
open GlobalEis Unfold GlobalSeries AdelicHN
open scoped Classical
noncomputable section
variable {G : Type} [Group G] {N V P K Γ U : Subgroup G} {f : G → ℂ}

lemma restrict_avg (hc : Abel P) (F : Periodic Γ K P f) (hu : U ≤ P)
    (split : ∀ p ∈ P, ∃ v ∈ V, ∃ u ∈ U, p = v*u) (inv : ∀ v ∈ V, ∀ x, f (v*x) = f x)
    (g : G) [Finite (J Γ K U g)] [Finite (J Γ K P g)] :
    ct Γ U K f g = ct Γ P K f g := by
  apply rectangle (fun (i : J Γ K P g) (j : J Γ K U g) => f (i.out.val*(j.out.val*g)))
  · intro i
    obtain ⟨v,hv,u,hmem,he⟩ := split _ i.out.property
    simp only [he,mul_assoc,inv v hv]
    exact mean_shift (hc.down hu) (F.sub hu) g hmem
  intro j
  refine Eq.trans (congrArg mean (funext fun i => ?_)) (mean_shift hc F g (hu j.out.property))
  rw [← mul_assoc,hc.comm i.out.property (hu j.out.property),mul_assoc]

structure Compatible (N P U V : Subgroup G) : Prop where
  n : Abel N
  p : Abel P
  vn : V ≤ N
  vp : V ≤ P
  up : U ≤ P
  split : ∀ p ∈ P, ∃ v ∈ V, ∃ u ∈ U, p = v*u
  exchange : ∀ a ∈ N, ∀ b ∈ U, ∃ v ∈ V, a*b = v*(b*a)

theorem iterate (H : Compatible N P U V) (FN : Periodic Γ K N f) (FP : Periodic Γ K P f)
    (hn : ∀ g, Finite (J Γ K N g)) (hp : ∀ g, Finite (J Γ K P g))
    (hu : ∀ g, Finite (J Γ K U g)) (hv : ∀ g, Finite (J Γ K V g)) (g : G) :
    ct Γ U K (ct Γ N K f) g = ct Γ N K (ct Γ P K f) g := by
  let b := ct Γ V K f
  have iN : Periodic Γ K N b := ct_period H.n FN H.vn
  have iP : Periodic Γ K P b := ct_period H.p FP H.vp
  have inv : ∀ v ∈ V, ∀ x, b (v*x) = b x :=
    fun _ h => ct_inv (H.n.down H.vn) (FN.sub H.vn) h
  have en : ct Γ N K b = ct Γ N K f := funext (fun x => reduce_avg H.n FN H.vn x)
  have ep : ct Γ U K b = ct Γ P K f := funext fun x =>
    (restrict_avg H.p iP H.up H.split inv x).trans (reduce_avg H.p FP H.vp x)
  have ex (a) (ha : a ∈ N) (u) (h : u ∈ U) (x) :
      b (a*(u*x)) = b (u*(a*x)) := by
    obtain ⟨v,hv,e⟩ := H.exchange a ha u h
    rw [← mul_assoc,e,mul_assoc,inv v hv,mul_assoc]
  rw [← en,← ep]
  change mean (fun j : J Γ K U g => ct Γ N K b (j.out.val*g)) =
    mean (fun i : J Γ K N g => ct Γ U K b (i.out.val*g))
  have l (j : J Γ K U g) := commute_avg H.n iN j.out.val
    (fun a ha => ex a ha _ j.out.property) g
  have r (i : J Γ K N g) := commute_avg (H.p.down H.up) (iP.sub H.up) i.out.val
    (fun u h x => (ex _ i.out.property _ h x).symm) g
  simp only [l,r]
  rw [swap (fun (j : J Γ K U g) (i : J Γ K N g) => b (j.out.val*(i.out.val*g)))]
  apply congrArg mean
  funext i
  apply congrArg mean
  funext j
  exact (ex _ i.out.property _ j.out.property _).symm

variable {A : Type} [CommRing A] {m : ℕ} {N' U' V' P' Γ' K' : Subgroup (Big m A)}
  {f' : Big m A → ℂ}

lemma cusp_iff (fin : ∀ g, Finite (J Γ' K' N' g)) :
    cuspidal Γ' K' N' f' ↔ ∀ g, ct Γ' N' K' f' g = 0 := by
  constructor
  · intro h g
    change (Nat.card (J Γ' K' N' g) : ℂ)⁻¹ * avgSum Γ' N' K' f' g = 0
    rw [cusp_sum h,mul_zero]
  intro h g B S hS
  have hn : (S.card : ℂ) ≠ 0 := by
    have ht : 0 < S.card := Finset.card_pos.mpr ⟨QuotientGroup.mk 1,hS _⟩
    exact_mod_cast ht.ne'
  have he := h g
  change mean (fun i : N' ⧸ B => f' (i.out.val*g)) = 0 at he
  rw [mean_eq _ S hS] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hn)

theorem compatible_cusp (H : Compatible N' P' U' V')
    (hl : ∀ a ∈ Γ', ∀ x, f' (a*x) = f' x) (hr : ∀ k ∈ K', ∀ x, f' (x*k) = f' x)
    (hn : ∀ g, Finite (J Γ' K' N' g)) (hp : ∀ g, Finite (J Γ' K' P' g))
    (hu : ∀ g, Finite (J Γ' K' U' g)) (hv : ∀ g, Finite (J Γ' K' V' g))
    (hc : cuspidal Γ' K' P' f') :
    cuspidal Γ' K' U' (ct Γ' N' K' f') := by
  apply (cusp_iff hu).mpr
  intro g
  rw [iterate H ⟨fun a h _ => hl a h,hr⟩ ⟨fun a h _ => hl a h,hr⟩ hn hp hu hv]
  have he : ct Γ' P' K' f' = 0 := funext ((cusp_iff hp).mp hc)
  rw [he]
  simp [ct,mean]

end
end ConstantTerm