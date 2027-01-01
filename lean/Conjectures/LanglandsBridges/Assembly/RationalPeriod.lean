import Conjectures.LanglandsBridges.Assembly.PeriodSum
open LiuSynthesis LiuAssembly
namespace V1Assembly
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Γ : Subgroup G}
set_option maxHeartbeats 3000000
attribute [local instance] RadicalData.localCompact RadicalData.compact

theorem rationalPeriod (d : RadicalData Γ) (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    (J : Subgroup G) (ho : IsOpen (J : Set G))
    (hJ : ∀ j ∈ J, ∀ g, f (g*j) = f g)
    (γ : G) (hγ : γ ∈ Γ) (hn : γ ∈ Subgroup.normalizer (d.N : Set G)) (g : G) :
    d.period.term f (γ*g) = d.period.term f g := by
  classical
  have conjN (a : G) (ha : a ∈ Subgroup.normalizer (d.N : Set G)) (n : d.N) :
      a*n.val*a⁻¹ ∈ d.N := (ha n.val).mp n.property
  let φ : d.cover →* d.N := {
    toFun := fun k => ⟨γ*k.val.val*γ⁻¹,conjN γ hn k.val⟩
    map_one' := by ext; simp
    map_mul' := by intro x y; ext; simp [mul_assoc] }
  have sur : Function.Surjective (fun k => (↑(φ k) : PeriodDomain Γ d.N)) := by
    intro y
    obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective y
    let m : d.N := ⟨γ⁻¹*n.val*(γ⁻¹)⁻¹,conjN γ⁻¹ (Subgroup.inv_mem _ hn) n⟩
    obtain ⟨k,hk⟩ := (compactCover (Γ.subgroupOf d.N) d.elliptic).choose_spec.2
      (QuotientGroup.mk (s:=Γ.subgroupOf d.N) m)
    refine ⟨k,QuotientGroup.eq.mpr ?_⟩
    have hh : k.val⁻¹ * m ∈ Γ.subgroupOf d.N := QuotientGroup.eq.mp hk
    have h : k.val.val⁻¹ * m.val ∈ Γ := hh
    have a := Γ.mul_mem (Γ.mul_mem hγ h) (Γ.inv_mem hγ)
    change (γ*k.val.val*γ⁻¹)⁻¹ * n.val ∈ Γ
    simpa [m,mul_assoc] using a
  let S := d.atLevel J g
  let := d.indexType J g ho
  have he (k : d.cover) : f ((φ k).val * (γ*g)) = f (k.val.val*g) := by
    change f (γ*k.val.val*γ⁻¹*(γ*g)) = _
    simp only [mul_assoc,inv_mul_cancel_left,hf.1 γ hγ]
  have hs (s : d.cover) (h : s ∈ S) (k : d.cover) :
      f ((φ (k*s)).val * (γ*g)) = f ((φ k).val * (γ*g)) := by
    rw [he,he]
    have hm : g⁻¹*s.val.val*(g⁻¹)⁻¹ ∈ J := h
    simpa only [Subgroup.coe_mul,inv_inv,mul_assoc,mul_inv_cancel_left] using
      hJ _ hm (k.val.val*g)
  have e := periodSum d.period f hf (γ*g) φ sur S hs
  change (Fintype.card (d.cover ⧸ S) : ℂ) * d.period.term f (γ*g) =
    ∑ x : d.cover ⧸ S, f ((φ x.out).val * (γ*g)) at e
  simp only [he] at e
  rw [← congrFun (d.average_eq J ho f hf hJ) g]
  unfold RadicalData.average
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)).mpr
  rw [mul_comm]
  exact e
#print axioms rationalPeriod
end V1Assembly
