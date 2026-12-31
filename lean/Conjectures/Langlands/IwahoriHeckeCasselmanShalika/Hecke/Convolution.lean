
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Sum

/-! Mixed convolution on invariant kernels, before imposing any support condition. -/


noncomputable section
namespace LFInfra.Hecke

open scoped Pointwise Classical

variable {G : Type*} [Group G] {Δ : Submonoid G} {H J K L : Subgroup G}
variable {R : Type*} [CommSemiring R]

def shift (g : G ⧸ K →₀ R) (x : G) : G ⧸ K →₀ R :=
  g.equivMapDomain (MulAction.toPerm x)

theorem shift_apply (g : G ⧸ K →₀ R) (x : G) (q : G ⧸ K) :
    shift g x q = g (x⁻¹ • q) := rfl

theorem shift_mul (g : G ⧸ K →₀ R) (x y : G) :
    shift g (x * y) = shift (shift g y) x := by
  ext q
  rw [shift_apply, shift_apply, shift_apply, mul_inv_rev, mul_smul]

theorem shift_right (g : Kernel R J K) : RightInv J (shift g.val) := by
  intro x a ha
  rw [shift_mul, show shift g.val a = g.val from translate_invariant g ha]

theorem shift_weigh (f : G ⧸ J →₀ R) (u : G → G ⧸ K →₀ R) (a : G) :
    shift (weigh f u) a = weigh f (fun x => shift (u x) a) :=
  map_weigh (Finsupp.domLCongr (MulAction.toPerm a)).toLinearMap f u

theorem product_invariant (f : Kernel R H J) (g : Kernel R J K) :
    weigh f.val (shift g.val) ∈ kernels R H K := by
  intro h hh q
  have e := weigh_left f (H.inv_mem hh) (shift_right g)
  simp only [shift_mul] at e
  rw [← shift_weigh] at e
  have t := congrArg (fun l : G ⧸ K →₀ R => l q) e
  simp only [shift_apply, inv_inv] at t
  exact t

/-- The result is a finite sum of translates of the second Finsupp. -/
def conv (f : Kernel R H J) (g : Kernel R J K) : Kernel R H K :=
  ⟨weigh f.val (shift g.val), product_invariant f g⟩

theorem conv_val (f : Kernel R H J) (g : Kernel R J K) :
    (conv f g).val = weigh f.val (shift g.val) := rfl

theorem conv_apply (f : Kernel R H J) (g : Kernel R J K) (z : G ⧸ K) :
    (conv f g).val z = ∑ q ∈ f.val.support, f.val q * g.val (q.out⁻¹ • z) := by
  rw [conv_val, weigh, Finsupp.sum_apply]
  rfl

theorem conv_reps (f : Kernel R H J) (g : Kernel R J K)
    (s : G ⧸ J → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) (z : G ⧸ K) :
    (conv f g).val z = ∑ q ∈ f.val.support, f.val q * g.val ((s q)⁻¹ • z) := by
  rw [conv_val, weigh_reps _ (shift_right g) s hs, Finsupp.finsetSum_apply]
  rfl

def convolution : Kernel R H J →ₗ[R] Kernel R J K →ₗ[R] Kernel R H K where
  toFun f :=
    { toFun := conv f
      map_add' := fun g h => by
        apply Subtype.ext
        have e : shift (g.val + h.val) = fun x => shift g.val x + shift h.val x := by
          funext x
          exact (Finsupp.domLCongr (R := R) (MulAction.toPerm x)).map_add g.val h.val
        change weigh f.val (shift (g.val + h.val)) = _
        rw [e, weigh_add]
        rfl
      map_smul' := fun r g => by
        apply Subtype.ext
        have e : shift (r • g.val) = fun x => r • shift g.val x := by
          funext x
          exact (Finsupp.domLCongr (R := R) (MulAction.toPerm x)).map_smul r g.val
        change weigh f.val (shift (r • g.val)) = _
        rw [e, weigh_smul]
        rfl }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    exact Subtype.ext ((Finsupp.linearCombination R
      (fun q : G ⧸ J => shift h.val q.out)).map_add f.val g.val)
  map_smul' r f := by
    apply LinearMap.ext
    intro g
    exact Subtype.ext ((Finsupp.linearCombination R
      (fun q : G ⧸ J => shift g.val q.out)).map_smul r f.val)

theorem supported_conv {f : Kernel R H J} {g : Kernel R J K}
    (hf : Supported Δ f) (hg : Supported Δ g) : Supported Δ (conv f g) := by
  intro z hz
  rw [conv_apply]
  apply Finset.sum_eq_zero
  intro q hq
  have hx : q.out ∈ Δ := by
    by_contra h
    have e := hf _ h
    rw [QuotientGroup.out_eq'] at e
    exact Finsupp.mem_support_iff.mp hq e
  have hy : q.out⁻¹ * z ∉ Δ := fun h => hz (by
    simpa only [mul_inv_cancel_left] using Δ.mul_mem hx h)
  exact (congrArg (f.val q * ·) (hg _ hy)).trans (mul_zero _)

end LFInfra.Hecke
