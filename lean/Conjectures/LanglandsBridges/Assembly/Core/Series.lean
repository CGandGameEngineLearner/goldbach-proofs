import Conjectures.LanglandsBridges.Assembly.Core.JetPeriod

open LiuAssembly LiuSynthesis
namespace LiuEisenstein
noncomputable section
variable {G : Type} [Group G] {Γ M : Subgroup G}

/-- Index P(F) ∖ H(F) via inversion, without normality. -/
abbrev Cosets (Γ Q : Subgroup G) := Γ ⧸ Q.subgroupOf Γ

def series (Γ Q : Subgroup G) (φ : G → ℂ) (g : G) : ℂ :=
  ∑' y : Cosets Γ Q, φ (y.out.val⁻¹ * g)

variable (Q : Subgroup G) (φ : G → ℂ)

theorem series_right (h : ∀ u ∈ M, ∀ g, φ (g * u) = φ g) (u : G) (hu : u ∈ M) (g : G) :
    series Γ Q φ (g*u) = series Γ Q φ g := by
  unfold series
  simp only [← mul_assoc,h u hu]

theorem series_left (h : ∀ u ∈ Γ, u ∈ Q → ∀ g, φ (u * g) = φ g)
    (u : G) (hu : u ∈ Γ) (g : G) : series Γ Q φ (u*g) = series Γ Q φ g := by
  let a : Γ := ⟨u,hu⟩
  let f (y : Cosets Γ Q) := φ (y.out.val⁻¹ * g)
  have he (k : Γ) : f ↑k = φ (k.val⁻¹ * g) := by
    obtain ⟨b,hb⟩ := QuotientGroup.mk_out_eq_mul (Q.subgroupOf Γ) k
    unfold f
    rw [hb,Subgroup.coe_mul,mul_inv_rev,mul_assoc,
      h _ (Γ.inv_mem b.val.property) (Q.inv_mem b.property)]
  refine Eq.trans ?_ ((MulAction.toPerm a⁻¹).tsum_eq f)
  apply tsum_congr
  intro y
  have hq : (MulAction.toPerm a⁻¹) y = (↑(a⁻¹ * y.out) : Cosets Γ Q) :=
    congrArg (fun z : Cosets Γ Q => a⁻¹ • z) (Quotient.out_eq y).symm
  rw [hq,he,Subgroup.coe_mul,mul_inv_rev,Subgroup.coe_inv,inv_inv,mul_assoc]

theorem series_hecke (Γ : Subgroup G) (hs : ∀ g : G,
    Summable (fun y : Cosets Γ Q => φ (y.out.val⁻¹ * g)))
    {k : ℕ} (b : Fin k → G) (c : ℂ) (he : ∀ g, ∑ i, φ (g*b i) = c * φ g) (g : G) :
    ∑ i, series Γ Q φ (g*b i) = c * series Γ Q φ g := by
  unfold series
  rw [← Summable.tsum_finsetSum (f := fun i (y : Cosets Γ Q) => φ (y.out.val⁻¹ * (g*b i)))
    (fun i _ => hs (g*b i)), ← tsum_mul_left]
  apply tsum_congr
  intro y
  simp only [← mul_assoc,he]

omit [Group G] in
/-- The identity Weyl summand cannot cancel against the others.
Each competing summand may need a different separating translation. -/
theorem identity_survives {I Z : Type}
    (T : Z → G → G) (c : Z → ℂ) (d : I → Z → ℂ)
    (v : G → ℂ) (w : I → G → ℂ)
    (hv : v ≠ 0) (ht : ∀ z g, v (T z g) = c z * v g)
    (hw : ∀ i z g, w i (T z g) = d i z * w i g)
    (hd : ∀ i, ∃ z, c z ≠ d i z) (s : Finset I) (a : ℂ) (ha : a ≠ 0)
    (r : I → ℂ) : ∃ g, a * v g + ∑ i ∈ s, r i * w i g ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing a r with
  | empty =>
    obtain ⟨g,h⟩ := Function.ne_iff.mp hv
    exact ⟨g,by simpa using mul_ne_zero ha (show v g ≠ 0 from h)⟩
  | @insert i s hi ih =>
    obtain ⟨z,hz⟩ := hd i
    obtain ⟨g,hg⟩ := ih (a * (c z - d i z)) (mul_ne_zero ha (sub_ne_zero.mpr hz))
      (fun j => r j * (d j z - d i z))
    by_contra! e
    apply hg
    have h := congrArg₂ (· - ·) (e (T z g)) (congrArg (d i z * ·) (e g))
    simp only [ht,hw,Finset.sum_insert hi,mul_add,Finset.mul_sum,sub_zero,mul_zero] at h
    calc
      _ = a * (c z * v g) + (r i * (d i z * w i g) + ∑ j ∈ s, r j * (d j z * w j g)) -
          (d i z * (a * v g) + (d i z * (r i * w i g) + ∑ j ∈ s, d i z * (r j * w j g))) := by
        have he : ∑ j ∈ s, r j * (d j z - d i z) * w j g =
            (∑ j ∈ s, r j * (d j z * w j g)) - ∑ j ∈ s, d i z * (r j * w j g) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [he]
        ring
      _ = _ := h


variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {n : ℕ} {D : Chart n}

/-- Data for the constant-term expansion on the domain of convergence.
The identity term is the inducing section itself. -/
structure Expansion (D : Chart n) (Γ Q : Subgroup G) (s : D.Ω → G → ℂ) where
  N : RadicalData Γ
  Z : Subgroup G
  r : ℕ
  w : D.Ω → Fin r → G → ℂ
  e : Z → TorusRing n
  d : Fin r → Z → TorusRing n
  sep : ∀ i, ∃ z, e z ≠ d i z
  id_action : ∀ x (z : Z) g, s x (z.val * g) = D.ev x (e z) * s x g
  other_action : ∀ x i (z : Z) g, w x i (z.val * g) = D.ev x (d i z) * w x i g
  constant : ∀ x g, N.period.term (series Γ Q (s x)) g = s x g + ∑ i, w x i g

theorem expansion_nonzero {Q : Subgroup G} {s : D.Ω → G → ℂ} (A : Expansion D Γ Q s)
    (hne : ∀ x, s x ≠ 0) (p : TorusRing n) (hpn : p ≠ 0) :
    ∃ x g, D.ev x p ≠ 0 ∧ series Γ Q (s x) g ≠ 0 := by
  classical
  choose z hz using A.sep
  let b (i : Fin A.r) := A.e (z i) - A.d i (z i)
  have hp : ∏ i, b i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i)
  have hx : ∃ x, D.ev x (p * ∏ i, b i) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hpn hp (D.separates (fun x => by rw [h,map_zero]))
  obtain ⟨x,hprod⟩ := hx
  rw [map_mul,map_prod] at hprod
  obtain ⟨hpx,hx⟩ := mul_ne_zero_iff.mp hprod
  have hd (i : Fin A.r) : ∃ a, D.ev x (A.e a) ≠ D.ev x (A.d i a) := by
    have hi := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
    unfold b at hi
    rw [map_sub] at hi
    exact ⟨z i,sub_ne_zero.mp hi⟩
  obtain ⟨g,hg⟩ := identity_survives (fun (a : A.Z) g => a.val * g)
    (fun a => D.ev x (A.e a)) (fun i a => D.ev x (A.d i a))
    (s x) (A.w x) (hne x) (A.id_action x) (A.other_action x) hd
    Finset.univ 1 one_ne_zero (fun _ => 1)
  simp only [one_mul,← A.constant] at hg
  refine ⟨x,?_⟩
  suffices ∃ g, series Γ Q (s x) g ≠ 0 by
    obtain ⟨g,h⟩ := this
    exact ⟨g,hpx,h⟩
  by_contra! h
  exact hg (by rw [funext h,A.N.period.term_constant])

theorem series_loc {Q : Subgroup G} {s : G → ℂ} (ho : IsOpen (M : Set G))
    (hl : ∀ u ∈ Γ, u ∈ Q → ∀ g, s (u*g) = s g)
    (hr : ∀ u ∈ M, ∀ g, s (g*u) = s g) :
    series Γ Q s ∈ locallyConstantQuotient Γ := by
  refine ⟨series_left Q s hl,?_⟩
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro a
  refine ⟨(fun b => a⁻¹ * b) ⁻¹' (M : Set G),
    ho.preimage (continuous_const.mul continuous_id),show a⁻¹ * a ∈ M by simp,?_⟩
  intro b hb
  simpa only [mul_inv_cancel_left] using series_right (Γ := Γ) Q s hr _ hb a

end
end LiuEisenstein
#print axioms LiuEisenstein.series_left
#print axioms LiuEisenstein.series_hecke
#print axioms LiuEisenstein.expansion_nonzero
#print axioms LiuEisenstein.series_loc
