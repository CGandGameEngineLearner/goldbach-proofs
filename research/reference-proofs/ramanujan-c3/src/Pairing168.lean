import Product168
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

def singleBatch (b : A.bi) := A.fromBatch (fun _ : Unit => b)

theorem single_support (b : A.bi) : (A.singleBatch b).t = b.val.support := by
  change A.supportBatch (fun _ : Unit => b) = _
  ext q
  simp [supportBatch]

def convolution (b c : A.bi) := A.productKernel (A.singleBatch b) () c

variable {V : Type} [AddCommGroup V] [Module ℂ V]
def sumOn (f : G → V) := Finsupp.linearCombination ℂ (fun q : G ⧸ A.K => f q.out)

theorem sum_read (f : G → V) (b : A.bi) :
    A.sumOn f b.val = ∑ q ∈ b.val.support, b.val q • f q.out := by
  rw [sumOn,Finsupp.linearCombination_apply,Finsupp.sum]

theorem translated_sum (f : G → V) (hf : ∀ g (k : A.K), f (g*k.val) = f g)
    (b : A.bi) (g : G) :
    A.sumOn f (A.translateCoeff b g) = ∑ q ∈ b.val.support, b.val q • f (g*q.out) := by
  rw [sumOn,Finsupp.linearCombination_apply,Finsupp.sum]
  change (∑ q ∈ b.val.support.map (MulAction.toPerm g).toEmbedding,
    A.translateCoeff b g q • f q.out) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro q _
  change A.translateCoeff b g (g • q) • f (g • q).out = _
  have h : (↑(g*q.out) : G ⧸ A.K) = g • q := by
    change g • (↑q.out : G ⧸ A.K) = _
    rw [show (↑q.out : G ⧸ A.K) = q from Quotient.out_eq q]
  obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul A.K (g*q.out)
  rw [h] at hk
  rw [translate_read,inv_smul_smul,hk,hf]

theorem convolution_read (f : G → V) (hf : ∀ g (k : A.K), f (g*k.val) = f g)
    (b c : A.bi) : A.sumOn f (A.convolution b c).val =
    ∑ q ∈ b.val.support, b.val q • ∑ p ∈ c.val.support, c.val p • f (q.out*p.out) := by
  change A.sumOn f (∑ q ∈ (A.singleBatch b).t, b.val q • A.translateCoeff c q.out) = _
  rw [map_sum,A.single_support]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul,A.translated_sum f hf]
#print axioms convolution_read
