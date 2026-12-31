
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Convolution

/-! Fubini for mixed levels, associativity on kernels, and the diagonal unit. -/


noncomputable section
namespace LFInfra.Hecke

open scoped Pointwise Classical

variable {G : Type*} [Group G] {Δ : Submonoid G} {H J K L : Subgroup G}
variable {R : Type*} [CommSemiring R]

/-- Reindex the inner sum by yK ↦ xyK. No representation is involved. -/
theorem weigh_conv {V : Type*} [AddCommMonoid V] [Module R V]
    (f : Kernel R H J) (g : Kernel R J K) {u : G → V} (hu : RightInv K u) :
    weigh (conv f g).val u = weigh f.val (fun x => weigh g.val (fun y => u (x * y))) := by
  let m := Finsupp.linearCombination R (fun q : G ⧸ K => u q.out)
  change m (weigh f.val (shift g.val)) = _
  rw [map_weigh]
  exact congrArg (weigh f.val) (funext fun x => weigh_translate g.val x hu)

theorem conv_assoc (f : Kernel R H J) (g : Kernel R J K) (h : Kernel R K L) :
    conv (conv f g) h = conv f (conv g h) := by
  apply Subtype.ext
  rw [conv_val, weigh_conv f g (shift_right h), conv_val, conv_val]
  apply congrArg (weigh f.val)
  funext x
  rw [shift_weigh]
  simp only [shift_mul]

def unitKernel (R : Type*) [CommSemiring R] (H : Subgroup G) : Kernel R H H :=
  ⟨Finsupp.single (QuotientGroup.mk 1) 1, by
    intro h hh q
    have e : h • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 := by
      change (QuotientGroup.mk (h * 1) : G ⧸ H) = QuotientGroup.mk 1
      rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
      exact hh
    rw [Finsupp.single_apply, Finsupp.single_apply]
    have t : (QuotientGroup.mk 1 : G ⧸ H) = h • q ↔ QuotientGroup.mk 1 = q := by
      rw [← e, MulAction.injective h |>.eq_iff, e]
    simp only [t]⟩

theorem weigh_unit {V : Type*} [AddCommMonoid V] [Module R V]
    {u : G → V} (hu : RightInv H u) : weigh (unitKernel R H).val u = u 1 := by
  rw [weigh_eq]
  exact (Finsupp.linearCombination_single R (v := fun q : G ⧸ H => u q.out) 1
    (QuotientGroup.mk 1)).trans ((one_smul _ _).trans (hu.out 1))

theorem unit_conv (f : Kernel R H J) : conv (unitKernel R H) f = f := by
  apply Subtype.ext
  rw [conv_val, weigh_unit (shift_right f)]
  ext q
  rw [shift_apply, inv_one, one_smul]

theorem conv_unit (f : Kernel R H J) : conv f (unitKernel R J) = f := by
  apply Subtype.ext
  rw [conv_val, weigh, Finsupp.sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (Finsupp.sum_single f.val)
  intro q _
  change f.val q • Finsupp.equivMapDomain (MulAction.toPerm q.out)
    (Finsupp.single (QuotientGroup.mk 1 : G ⧸ J) (1 : R)) = Finsupp.single q (f.val q)
  have e : MulAction.toPerm q.out (QuotientGroup.mk 1 : G ⧸ J) = q := by
    change QuotientGroup.mk (q.out * 1) = q
    rw [mul_one, QuotientGroup.out_eq']
  rw [Finsupp.equivMapDomain_single, e, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem supported_unit (H : Subgroup G) (h : H.toSubmonoid ≤ Δ) :
    Supported Δ (unitKernel R H) := by
  intro x hx
  apply Finsupp.single_eq_of_ne
  intro e
  have ht := QuotientGroup.eq.mp e.symm
  rw [inv_one, one_mul] at ht
  exact hx (h ht)

end LFInfra.Hecke
