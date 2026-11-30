import New.Congruences.FirstOrder.RitterWeissTate
import New.Congruences.BrumerStark.RibetReciprocity

/-! # The integral universal cocycle of the reciprocity extension

For a finite quotient Q of Γ, push the fundamental class out by reciprocity.
A section of Γ → Q and a cochain comparing its factor set with the pushed-out
class give the universal cocycle in the native Tate term (DKSW (88), §5).
No division by the order of Q or the order of complex conjugation occurs. -/

namespace ERH.DKRibet

open LinearMap Submodule New New.OddPart.RitterWeiss.Tate

variable {Γ Q M : Type*} [Group Γ] [CommGroup Q] [Fintype Q] [AddCommGroup M]
variable (π : Γ →* Q) (s : Q → Γ) (hs : Function.RightInverse s π)

/-- The kernel factor in g = n(g) s(πg). -/
def sectionRemainder (g : Γ) : π.ker := ⟨g * (s (π g))⁻¹, by simp [hs _]⟩

/-- The section's multiplication factor before applying reciprocity. -/
def sectionFactor (q r : Q) : π.ker :=
  ⟨s q * s r * (s (q*r))⁻¹, by simp [hs _]⟩

omit [Fintype Q] in
private theorem remainder_mul (g h : Γ) :
    sectionRemainder π s hs (g*h) =
      sectionRemainder π s hs g * kernelConjugate π (s (π g)) (sectionRemainder π s hs h) *
        sectionFactor π s hs (π g) (π h) := by
  apply Subtype.ext
  simp only [sectionRemainder, kernelConjugate, sectionFactor, Subgroup.coe_mul, map_mul]
  group

variable [TopologicalSpace Q] [TopologicalSpace M] [DiscreteTopology M]
  {ρ : Representation ℤ Q M} (f : Z2 ρ) (rec : π.ker →* Multiplicative M) (z : Q → M)

/-- The integral lift of [πg]−[1] to the reciprocity pushout. The cochain z permits
the fundamental class and the section factor to have different representatives. -/
noncomputable def tateUniversalClass (g : Γ) : M × Delta Q :=
  inclusion f ((rec (sectionRemainder π s hs g)).toAdd + z (π g)) + barLift f (π g)

/-- The universal element maps to the actual augmentation difference in the
regular representation. This also computes each local boundary in (82). -/
theorem tateUniversalClass_differential (g : Γ) :
    differential f (tateUniversalClass π s hs f rec z g) =
      MonoidAlgebra.of ℤ Q (π g) - 1 := by
  classical
  apply (coordinates Q).injective
  change coordinates Q ((coordinates Q).symm (0 + bar (π g)).val) = _
  rw [LinearEquiv.apply_symm_apply, zero_add, map_sub]
  change Pi.single (π g) 1 - Pi.single 1 1 =
    coordinates Q (MonoidAlgebra.single (π g) 1) - coordinates Q (MonoidAlgebra.single 1 1)
  have hc (q : Q) : coordinates Q (MonoidAlgebra.single q 1) = Pi.single q 1 :=
    Finsupp.linearEquivFunOnFinite_single ℤ ℤ Q q 1
  rw [hc,hc]

variable (heq : ∀ g n, (rec (kernelConjugate π g n)).toAdd = ρ (π g) (rec n).toAdd)
  (hf : ∀ q r, (rec (sectionFactor π s hs q r)).toAdd =
    f.val (q,r) + (ρ q (z r) - z (q*r) + z q))

include heq hf in
/-- The defining cocycle identity of DKSW Theorem 5.1(3) in the integral Tate action. -/
theorem tateUniversalClass_mul (g h : Γ) :
    tateUniversalClass π s hs f rec z (g*h) =
      tateUniversalClass π s hs f rec z g + action f (π g) (tateUniversalClass π s hs f rec z h) := by
  have hb := barLift_coboundary f (π g) (π h)
  have hi (q : Q) (m : M) : action f q (inclusion f m) = inclusion f (ρ q m) :=
    (DFunLike.congr_fun ((inclusion f).isIntertwining' q) m).symm
  have hrem : (rec (sectionRemainder π s hs (g*h))).toAdd =
      (rec (sectionRemainder π s hs g)).toAdd +
      ρ (π g) (rec (sectionRemainder π s hs h)).toAdd +
      (f.val (π g,π h) + (ρ (π g) (z (π h)) - z (π g * π h) + z (π g))) := by
    rw [remainder_mul,rec.map_mul,rec.map_mul,toAdd_mul,toAdd_mul,heq,hs _,hf]
  have hbar : barLift f (π g * π h) =
      action f (π g) (barLift f (π h)) + barLift f (π g) - inclusion f (f.val (π g,π h)) := by
    rw [← hb]
    abel
  simp only [tateUniversalClass,hrem,π.map_mul,hbar,map_add,map_sub,hi]
  abel

include hf in
/-- Its value on the kernel is precisely the reciprocity map. -/
theorem tateUniversalClass_ker (h1 : s 1 = 1) (n : π.ker) :
    tateUniversalClass π s hs f rec z n.val = inclusion f (rec n).toAdd := by
  have hz := hf 1 1
  have hfac : sectionFactor π s hs 1 1 = 1 := Subtype.ext (by simp [sectionFactor,h1])
  rw [hfac, map_one] at hz
  simp only [map_one, one_apply_eq_self, one_mul, sub_self, zero_add] at hz
  have hn : sectionRemainder π s hs n.val = n := Subtype.ext (by simp [sectionRemainder,show π n.val = 1 from n.property,h1])
  apply Prod.ext
  · change (rec (sectionRemainder π s hs n.val)).toAdd + z (π n.val) + f.val (1,1) = _
    rw [hn, show π n.val = 1 from n.property]
    change (rec n).toAdd + z 1 + f.val (1,1) = (rec n).toAdd
    change (0:M) = f.val (1,1) + z 1 at hz
    rw [add_assoc, add_comm (z 1), ← hz, add_zero]
  · change 0 + (bar (π n.val)) = (0 : Delta Q)
    rw [zero_add, show π n.val = 1 from n.property]
    exact Subtype.ext (sub_self _)

omit [TopologicalSpace Q] in
/-- The standard integral bar elements generate the augmentation lattice. -/
theorem sum_smul_bar (x : Delta Q) : ∑ q : Q, x.val q • bar q = x := by
  classical
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower]
  simp only [bar, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← aug_apply Q,
    show aug Q x.val = 0 from x.property, zero_smul, sub_zero]
  funext i
  simp [Pi.single_apply, Finset.sum_apply]

include hf in
/-- Surjectivity from the integral group ring in Theorem 5.1(3), expressed as
generation by the universal values. This uses reciprocity only on the kernel. -/
theorem tateUniversalClass_span (h1 : s 1 = 1) (hr : Function.Surjective rec) :
    span ℤ (Set.range (tateUniversalClass π s hs f rec z)) = ⊤ := by
  let u := tateUniversalClass π s hs f rec z
  let S := span ℤ (Set.range u)
  have left (m : M) : (m,(0:Delta Q)) ∈ S := by
    obtain ⟨n,hn⟩ := hr (Multiplicative.ofAdd m)
    have h := tateUniversalClass_ker π s hs f rec z hf h1 n
    rw [hn] at h
    exact (h ▸ subset_span (Set.mem_range_self n.val) : inclusion f m ∈ S)
  have right (q : Q) : ((0:M),bar q) ∈ S := by
    have h := S.sub_mem (subset_span (Set.mem_range_self (s q))) (left (u (s q)).1)
    have he : u (s q) - ((u (s q)).1,0) = (0,bar q) := by
      apply Prod.ext
      · exact sub_self _
      · change (0 + bar (π (s q))) - 0 = bar q
        simp [hs q]
    exact he ▸ h
  apply eq_top_iff'.2
  rintro ⟨m,x⟩
  have hrx : ((0:M),x) ∈ S := by
    rw [← sum_smul_bar x]
    let ι := LinearMap.inr ℤ M (Delta Q)
    change ι (∑ q, x.val q • bar q) ∈ S
    rw [map_sum]
    exact S.sum_mem (fun q _ ↦ by rw [map_smul]; exact S.smul_mem _ (right q))
  exact (show (m,(0:Delta Q)) + (0,x) = (m,x) by simp) ▸ S.add_mem (left m) hrx

end ERH.DKRibet
