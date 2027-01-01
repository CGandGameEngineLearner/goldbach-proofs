import Conjectures.LanglandsBridges.Assembly.Core.Section
import Conjectures.LanglandsBridges.Assembly.Core.ProjectedMean
import Conjectures.LanglandsBridges.DanusLocalIwasawaSupport

open MeasureTheory LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
namespace LiuEisenstein
noncomputable section
attribute [local instance] LeviSection.grp
variable {G : Type} [Group G] {Γ M Q : Subgroup G} {n : ℕ} {D : Chart n}
  {S : LeviSection D Γ M Q} {H : Subgroup G}

/-- Local input for one embedded place H. J is the projection of
the intersection of the product level M with the parabolic Q.
The character includes the half modulus and constant twist. -/
structure LocalLevi (S : LeviSection D Γ M Q) (H : Subgroup G) where
  lift : ∀ g ∈ H, ∃ a : Q, a.val ∈ H ∧ a.val⁻¹*g ∈ M
  shift : Q → (Fin n → ℤ)
  factor : Q → ℂ
  monomial : ∀ (a : Q), a.val ∈ H → ∀ x : D.Ω,
    (S.twist x (S.proj a) : ℂ) = factor a * ∏ j, x.val j ^ shift a j
  coeff : Q → ℂ
  eigen : ∀ a : Q, a.val ∈ H →
    MeanEigen ((M.subgroupOf Q).map S.proj) S.φ (S.proj a) (coeff a)

namespace LocalLevi
variable (B : LocalLevi S H)

def pick (g : G) (h : g ∈ H) : Q := (B.lift g h).choose

theorem pick_mem (g : G) (h : g ∈ H) : (B.pick g h).val ∈ H :=
  (B.lift g h).choose_spec.1

theorem picked (g : G) (h : g ∈ H) : (B.pick g h).val⁻¹*g ∈ M :=
  (B.lift g h).choose_spec.2

def transform {k : ℕ} (p : Fin k → Q) : TorusRing n :=
  ∑ i, AddMonoidAlgebra.single (B.shift (p i)) (B.factor (p i) * B.coeff (p i))

theorem transform_eval {k : ℕ} (p : Fin k → Q) (hp : ∀ i, (p i).val ∈ H) (x : D.Ω) :
    D.ev x (B.transform p) =
      ∑ i, (S.twist x (S.proj (p i)) : ℂ) * B.coeff (p i) := by
  unfold transform
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.monomial, B.monomial _ (hp i)]
  ring

theorem transform_one {k : ℕ} (p : Fin k → Q) :
    atOne n (B.transform p) = ∑ i, B.factor (p i) * B.coeff (p i) := by
  simp [transform,atOne,AddMonoidAlgebra.lift_single]

include B in
theorem outside (hN : ∀ j ∈ M, ∀ a ∈ H, j*a*j⁻¹ ∈ H)
    (g : G) (h : ¬ ∃ a : Q, a.val⁻¹*g ∈ M) (u : G) (hu : u ∈ H)
    (x : D.Ω) : S.induce x (g*u) = 0 := by
  have hi : ∀ a ∈ H, ∃ p : Q, ∃ j : M, a = p.val*j.val := by
    intro a ha
    exact ⟨B.pick a ha,⟨_,B.picked a ha⟩,(mul_inv_cancel_left _ _).symm⟩
  have he := (DanusLocalIwasawaSupport G Q M H hi hN).2.1 u ⟨1,⟨u,hu⟩,1,by simp⟩ g
  have ht : ¬ ∃ a : Q, a.val⁻¹*(g*u) ∈ M := by
    rintro ⟨a,ha⟩
    obtain ⟨q,m,hm⟩ := he.mp ⟨a,⟨_,ha⟩,(mul_inv_cancel_left _ _).symm⟩
    exact h ⟨q,by rw [hm,inv_mul_cancel_left]; exact m.property⟩
  simp only [LeviSection.induce,dite_eq_right ht]

variable [TopologicalSpace G] [IsTopologicalGroup G]
set_option maxHeartbeats 1500000
theorem on_parabolic (ho : IsOpen (M : Set G)) (hc : IsCompact (M.subgroupOf Q : Set Q))
    {v : G} {k : ℕ} {b : Fin k → G} (hb : Reps M v k b)
    (p : Fin k → Q) (hp : ∀ i, (p i).val ∈ H) (hm : ∀ i, (p i).val⁻¹*b i ∈ M)
    (x : D.Ω) (q : Q) :
    ∑ i, S.induce x (q.val * b i) = D.ev x (B.transform p) * S.value x q := by
  let K := M.subgroupOf Q
  have hop : IsOpen (K : Set Q) := ho.preimage continuous_subtype_val
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let w (a : Q) := (S.twist x (S.proj a) : ℂ)
  have aux (a : Q) (i : Fin k) :
      S.induce x (a.val * b i) = w a * w (p i) * S.φ (S.proj a * S.proj (p i)) := by
    have he := S.formula x (a * p i) _ (hm i)
    simpa only [Subgroup.coe_mul,mul_assoc,mul_inv_cancel_left,LeviSection.value,map_mul,
      Units.val_mul,w] using he
  let y := ∑ i, S.induce x (q.val*b i)
  have hy (a : K) :
      ∑ i, (w q * w (p i)) * S.φ (S.proj q * S.proj a.val⁻¹ * S.proj (p i)) = y := by
    have hm' : (a.val⁻¹).val ∈ M := M.inv_mem a.property
    refine Eq.trans ?_ (sum_left M hb (S.induce x) (S.invariant_right x) q.val hm')
    apply Finset.sum_congr rfl
    intro i _
    change _ = S.induce x ((q * a.val⁻¹).val * b i)
    have hw : w (q * a.val⁻¹) = w q := by
      unfold w
      rw [map_mul,map_mul,S.trivial_right x _ hm',mul_one]
    rw [aux,hw,map_mul]
  have e := many_average K S.proj S.φ hop S.right μ p (fun i => w q * w (p i))
    (fun i => B.coeff (p i)) (fun i => B.eigen _ (hp i)) (S.proj q) y hy
  rw [B.transform_eval _ hp]
  refine e.trans ?_
  simp only [LeviSection.value, w,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- The section equation holds on every coset, including outside Q M. -/
theorem induction_hecke (ho : IsOpen (M : Set G))
    (hc : IsCompact (M.subgroupOf Q : Set Q))
    (hN : ∀ j ∈ M, ∀ a ∈ H, j*a*j⁻¹ ∈ H)
    {v : G} {k : ℕ} {b : Fin k → G} (hb : Reps M v k b)
    (hh : ∀ i, b i ∈ H) (x : D.Ω) (g : G) :
    ∑ i, S.induce x (g*b i) =
      D.ev x (B.transform (fun i => B.pick (b i) (hh i))) * S.induce x g := by
  by_cases h : ∃ a : Q, a.val⁻¹*g ∈ M
  · obtain ⟨a,ha⟩ := h
    have eq := sum_left M hb (S.induce x) (S.invariant_right x) a.val ha
    simp only [mul_inv_cancel_left] at eq
    have hv := S.formula x a _ ha
    rw [mul_inv_cancel_left] at hv
    rw [eq,hv]
    exact B.on_parabolic ho hc hb _ (fun i => B.pick_mem _ _) (fun i => B.picked _ _) x a
  rw [show S.induce x g = 0 by simp only [LeviSection.induce,dite_eq_right h],mul_zero]
  exact Finset.sum_eq_zero fun i _ => B.outside hN g h _ (hh i) x

end LocalLevi
end
end LiuEisenstein

#print axioms LiuEisenstein.LocalLevi.transform_eval
#print axioms LiuEisenstein.LocalLevi.on_parabolic
#print axioms LiuEisenstein.LocalLevi.induction_hecke
