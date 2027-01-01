import Conjectures.LanglandsBridges.Assembly.Core.InductionHecke
import Conjectures.LanglandsBridges.Assembly.Core.FromPair

open LiuSynthesis LiuAssembly
namespace LiuEisenstein
noncomputable section
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    [DecidableEq I] (v : I)

abbrev placeGroup : Subgroup (Adeles G K) := (RestrictedProduct.mulSingleMonoidHom K v).range

theorem place_normal (x : Adeles G K) (a : Adeles G K) (ha : a ∈ placeGroup G K v) :
    x*a*x⁻¹ ∈ placeGroup G K v := by
  obtain ⟨y,rfl⟩ := ha
  refine ⟨x v * y * (x v)⁻¹,?_⟩
  change RestrictedProduct.mulSingle K v _ =
    x * RestrictedProduct.mulSingle K v y * x⁻¹
  ext i
  by_cases h : i = v
  · subst i; simp
  · simp [h]

variable {Γ M Q : Subgroup (Adeles G K)} {n : ℕ} {D : Chart n}
  {S : LeviSection D Γ M Q} (B : LocalLevi S (placeGroup G K v))

def choiceAt (a : G v) : Q :=
  B.pick (RestrictedProduct.mulSingle K v a) ⟨a,rfl⟩

def localPolynomial {k : ℕ} (b : Fin k → G v) : TorusRing n :=
  B.transform (fun i => choiceAt G K v B (b i))

theorem localPolynomial_one {k : ℕ} (b : Fin k → G v) :
    atOne n (localPolynomial G K v B b) =
      ∑ i, B.factor (choiceAt G K v B (b i)) * B.coeff (choiceAt G K v B (b i)) :=
  B.transform_one _

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [Fact (∀ i, IsOpen (K i : Set (G i)))]
    (L : ∀ i, Subgroup (G i))
    (hM : ∀ y, y ∈ M ↔ ∀ i, y i ∈ L i)
    (ho : IsOpen (M : Set (Adeles G K))) (hc : IsCompact (M : Set (Adeles G K)))
    (hQ : IsClosed (Q : Set (Adeles G K))) (hv : L v = K v)

include hM ho hc hQ hv in
theorem at_place {a : G v} {k : ℕ} {b : Fin k → G v}
    (hb : Reps (K v) a k b) (x : D.Ω) (g : Adeles G K) :
    ∑ i, S.induce x (g * RestrictedProduct.mulSingle K v (b i)) =
      D.ev x (localPolynomial G K v B b) * S.induce x g := by
  have hg := globalReps G K L M hM v a b (by rwa [hv])
  have hcomp : IsCompact (M.subgroupOf Q : Set Q) :=
    hQ.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  exact B.induction_hecke ho hcomp (fun j _ => place_normal G K v j)
    hg (fun i => ⟨b i,rfl⟩) x g

include hM ho hc hQ hv in
/-- Equality holds in the Laurent ring, hence at singular specializations
as well. In particular a change of Iwasawa lifts does not change the result. -/
theorem independent (B' : LocalLevi S (placeGroup G K v)) {a : G v}
    {k l : ℕ} {b : Fin k → G v} {d : Fin l → G v}
    (hb : Reps (K v) a k b) (hd : Reps (K v) a l d) :
    localPolynomial G K v B b = localPolynomial G K v B' d := by
  apply D.separates
  intro x
  obtain ⟨g,hg⟩ := Function.ne_iff.mp (S.nonzero x)
  apply mul_right_cancel₀ (show S.induce x g ≠ 0 from hg)
  rw [← at_place G K v B L hM ho hc hQ hv hb,← at_place G K v B' L hM ho hc hQ hv hd]
  exact sum_unique M (fun u => S.induce x (g*u))
    (fun u m hm => by simpa only [mul_assoc] using S.invariant_right x m hm (g*u))
    (globalReps G K L M hM v a b (by rwa [hv]))
    (globalReps G K L M hM v a d (by rwa [hv]))

end
end LiuEisenstein
#print axioms LiuEisenstein.at_place
#print axioms LiuEisenstein.independent
