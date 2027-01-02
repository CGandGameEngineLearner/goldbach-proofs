import Conjectures.LanglandsBridges.Assembly.LiuV4.FormShift
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension MvPolynomial
set_option maxHeartbeats 4000000
variable {F E I J N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
  {σ : G F →* Equiv.Perm J} {d : G F → U J (B F)}
  {Q : Subgroup (U J (B F))} {c : N → M J (B F)}

def SeparableCode (F : Type) [Field F] (f : Code I J (B F)) :=
  ∀ z m, IsSeparable F ((f z).coeff m)

theorem common (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hc : Frame Q d σ c) (f : Code I J (B F)) (b : Code J I (B F))
    (sf : SeparableCode F f) (sb : SeparableCode F b) :
    ∃ L : IntermediateField F (B F), FiniteDimensional F L ∧ Algebra.IsSeparable F L ∧
      (∀ k i j, c k i j ∈ L) ∧
      (∀ z m, m ∈ (f z).support → (f z).coeff m ∈ L) ∧
      (∀ z m, m ∈ (b z).support → (b z).coeff m ∈ L) := by
  classical
  let D := Set.range (fun z : N × J × J => c z.1 z.2.1 z.2.2)
  let A := ⋃ z, ((f z).coeffs : Set (B F))
  let C := ⋃ z, ((b z).coeffs : Set (B F))
  have fin : (D ∪ A ∪ C).Finite := ((Set.finite_range _).union
    (Set.finite_iUnion fun _ => Finset.finite_toSet _)).union (Set.finite_iUnion fun _ => Finset.finite_toSet _)
  have sep : D ∪ A ∪ C ⊆ sc F := by
    rintro x ((⟨z,rfl⟩|ha)|hb)
    · exact mem_separableClosure_iff.mpr ((hc.fix _).1 _ _)
    · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp ha
      obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hz
      exact mem_separableClosure_iff.mpr (sf z m)
    · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hb
      obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hz
      exact mem_separableClosure_iff.mpr (sb z m)
  obtain ⟨L,hL,sl,sub,_⟩ := contain p ho _ fin sep
  exact ⟨L,hL,sl,fun k i j => sub (Or.inl (Or.inl ⟨(k,i,j),rfl⟩)),
    fun z m hm => sub (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨z,mem_coeffs_iff.mpr ⟨m,hm,rfl⟩⟩))),
    fun z m hm => sub (Or.inr (Set.mem_iUnion.mpr ⟨z,mem_coeffs_iff.mpr ⟨m,hm,rfl⟩⟩))⟩

variable [TopologicalSpace E] [IsTopologicalDivisionRing E]
theorem evalOrbit {Z : Type} (e : B F →+* E) (L : IntermediateField F (B F))
    (x : G F → Z → E) (hx : ∀ i, (fun g => x g i) ∈ orbitSpan e L)
    (f : MvPolynomial Z (B F)) (hf : ∀ m ∈ f.support, f.coeff m ∈ L) :
    (fun g => eval₂Hom (eg e g) (x g) f) ∈ orbitSpan e L := by
  have eq : (fun g => eval₂Hom (eg e g) (x g) f) =
      ∑ m ∈ f.support, (fun g : G F => e (g (f.coeff m))) *
        ∏ i ∈ m.support, (fun g => x g i) ^ m i := by
    funext g
    simp only [coe_eval₂Hom,eval₂_eq,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,Pi.pow_apply]
    rfl
  rw [eq]
  exact sum_mem fun m hm => mul_mem (orbit_gen e L _ (hf m hm))
    (prod_mem fun i _ => pow_mem (hx i) _)
end LiuGlobalTransfer.Form
