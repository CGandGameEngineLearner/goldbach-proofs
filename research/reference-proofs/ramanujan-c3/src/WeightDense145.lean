import Source145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

omit [Algebra K L] in
theorem exponent [IsAlgClosed K] (a b : ℤ) (h : ∀ u : Kˣ, u ^ a = u ^ b) : a = b := by
  classical
  by_contra hn
  have hpos := Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hy
  let t := Units.mk0 y hy.1
  have ht : t ≠ 1 := fun h => hy.2 (congrArg Units.val h)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : K) hpos
  have he : z ≠ 0 := by
    intro e
    rw [e,zero_pow hpos.ne'] at hz
    exact t.ne_zero hz.symm
  let u := Units.mk0 z he
  have hd : u ^ (a-b) = 1 := by rw [_root_.zpow_sub,h u,mul_inv_cancel]
  have hp : u ^ (a-b).natAbs = 1 := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_total (a-b) 0 with hl|hl
    · rw [abs_of_nonpos hl,_root_.zpow_neg,hd,inv_one]
    rw [abs_of_nonneg hl,hd]
  apply ht
  apply Units.ext
  rw [← hz]
  exact congrArg Units.val hp

def restrictChar (a : Weight r) : SplitPoints r K →* L :=
  (algebraMap K L).toMonoidHom.comp (weightCharacter K a)

theorem char_inj [IsAlgClosed K] :
    Function.Injective (restrictChar (K := K) (L := L) (r := r)) := by
  intro a b e
  funext i
  apply exponent (K := K)
  intro u
  apply Units.ext
  let t : SplitPoints r K := fun j => if j = i then u else 1
  have he := DFunLike.congr_fun e t
  have h : weightCharacter K a t = weightCharacter K b t :=
    (algebraMap K L).injective he
  simpa [weightCharacter,wtEval,t,apply_ite] using h

#print axioms char_inj

theorem dense [IsAlgClosed K] (g : SplitPoints r L → L) (hg : g ∈ weightSpan L r)
    (he : ∀ t : SplitPoints r K, g (change (algebraMap K L) t) = 0) :
    ∀ t, g t = 0 := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  have e (t : SplitPoints r L) : g t = ∑ a ∈ c.support, c a * weightCharacter L a t := by
    simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun hc t).symm
  have hi := (linearIndependent_monoidHom (SplitPoints r K) L).comp _
    (char_inj (K := K) (L := L) (r := r))
  have hz : ∀ a ∈ c.support, c a = 0 := by
    refine linearIndependent_iff'.mp hi c.support c ?_
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [← he t,e]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (c a * ·) (weight (L := L) a t)
  intro t
  rw [e]
  exact Finset.sum_eq_zero fun a h => by rw [hz a h,zero_mul]

#print axioms dense
