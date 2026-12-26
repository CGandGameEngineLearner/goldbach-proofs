import Conjectures.TriangleLogSaving.Ou01.Assembly

namespace OV01
open PairErasure Finset

/- The construction of the linear map and the elimination on P adapt
   PairErasure.deficient and PairErasure.bad from OU01 by rrnadesuwa. -/

private def J := I \ (P ∪ {27})

private theorem j_size : J.card = D.card := by decide +kernel

private theorem extends_zero (y : ℕ → ℝ)
    (h : ∀ a ∈ checks, ∑ i ∈ I, (z a i : ℝ) * y i = 0)
    (u : ∀ i ∈ J, y i = 0) : ∀ i ∈ I, y i = 0 := by
  have hi : 27 ∈ fam := by decide +kernel
  have off (q : ℕ) (hq : q ∈ I) (hn : q ≠ 27) (np : q ∉ P) : y q = 0 :=
    u _ (mem_sdiff.mpr ⟨hq, by simp [np,hn]⟩)
  have onP (i : ℕ) (hp : i ∈ P) : y i = 0 := by
    obtain ⟨a,ha,nz,zero⟩ := piv_basis i hp
    have ha' : a ∈ checks := mem_Ico.mpr
      ⟨le_trans (by decide : 171 ≤ 172) (mem_Ico.mp ha).1,(mem_Ico.mp ha).2⟩
    have e := h a ha'
    rw [sum_eq_single_of_mem i (pivots.2.1 hp) (by
      intro q hq hn
      by_cases qp : q ∈ P
      · rw [zero q qp hn,Int.cast_zero,zero_mul]
      by_cases hq' : q = 27
      · rw [hq',zeros a ha 27 hi,Int.cast_zero,zero_mul]
      rw [off q hq hq' qp,mul_zero])] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast nz)
  have away (q : ℕ) (hq : q ∈ I) (hn : q ≠ 27) : y q = 0 := by
    by_cases hp : q ∈ P
    · exact onP q hp
    exact off q hq hn hp
  intro i him
  by_cases e : i = 27
  · subst i
    have eq := h 171 (by decide)
    rw [sum_eq_single_of_mem 27 him (by
      intro q hq hn
      rw [away q hq hn,mul_zero])] at eq
    have nz : z 171 27 ≠ 0 := by decide +kernel
    exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast nz)
  exact away i him e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem realize (y : ℕ → ℝ) (h : ∀ a ∈ checks, ∑ i ∈ I, (z a i : ℝ) * y i = 0) :
    ∃ d : ℕ → ℝ, ∀ i ∈ I, lin d i = y i := by
  classical
  let liftD (f : ↥D → ℝ) (x : ℕ) := if h : x ∈ D then f ⟨x,h⟩ else 0
  let L : (↥D → ℝ) →ₗ[ℝ] (↥J → ℝ) := {
    toFun := fun f i => lin (liftD f) i.val
    map_add' := by
      intro a b
      ext i
      simp only [lin, Pi.add_apply, ← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [liftD,dite_eq_left hx,Pi.add_apply]
      split <;> ring
    map_smul' := by
      intro c a
      ext i
      simp only [lin, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [liftD,dite_eq_left hx, Pi.smul_apply, smul_eq_mul]
      split <;> ring }
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro f hf
    have hz : ∀ i ∈ J, lin (liftD f) i = 0 :=
      fun i hi => congrFun (LinearMap.mem_ker.mp hf) ⟨i,hi⟩
    have eq := full_rank (extends_zero _ (fun _ ha => relation _ ha) hz)
    change f = 0
    ext x
    simpa [liftD,x.property] using eq x.val x.property
  have dim : Module.finrank ℝ (↥D → ℝ) = Module.finrank ℝ (↥J → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, j_size]
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    (fun i => y i.val)
  refine ⟨liftD f, ?_⟩
  have z0 : ∀ i ∈ I, lin (liftD f) i - y i = 0 := by
    apply extends_zero
    · intro a ha
      simp only [mul_sub,sum_sub_distrib,relation _ ha,h a ha,sub_self]
    · exact fun i hi => sub_eq_zero.mpr (congrFun hf ⟨i,hi⟩)
  exact fun i hi => sub_eq_zero.mp (z0 i hi)

end OV01
