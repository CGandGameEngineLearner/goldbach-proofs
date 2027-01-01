import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Incomplete

namespace Packet.Cuspidal
open GlobalEis Function Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {G I Z : Type} {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}
  {lift : I → G → G} {tw : Family G} {J : G → Type} {move : ∀ g, J g → G}

lemma cut_stable (n : ℤ) : ∀ x : space h U, strip h x.val n ∈ space h U := by
  apply induction
  · rw [show strip h (0 : space h U).val n = 0 by funext g; simp [strip]]
    exact (space h U).zero_mem
  · intro x y hx hy
    have he : strip h (x+y).val n = strip h x.val n + strip h y.val n := by
      funext g; simp only [strip,Submodule.coe_add,Pi.add_apply]; split <;> simp
    rw [he]
    exact (space h U).add_mem hx hy
  · intro c x hx
    have he : strip h (c • x).val n = c • strip h x.val n := by
      funext g; simp only [strip,Submodule.coe_smul_of_tower,Pi.smul_apply]; split <;> simp
    rw [he]
    exact (space h U).smul_mem c hx
  intro e f hf k
  rw [p_val hf]
  by_cases he : k = n
  · subst k
    have he : strip h (strip h f n) n = strip h f n := by
      funext g; unfold strip; split <;> simp
    rw [he]
    exact strip_mem h hf n
  · have he' : strip h (strip h f k) n = 0 := by
      funext g
      by_cases hg : h g = n
      · simp [strip,hg,Ne.symm he]
      · simp [strip,hg]
    rw [he']
    exact (space h U).zero_mem

lemma finite_shifts (s : Scale h U) (g : G) :
    ∀ x : space h U, HasFiniteSupport (fun i => x.val (s.act i g)) := by
  apply induction
  · simp [HasFiniteSupport]
  · exact fun _ _ hx hy => hx.add hy
  · exact fun c _ hx => hx.mul_right (fun _ => c)
  intro e f hf n
  rw [p_val hf]
  apply (Set.finite_singleton ((h g - n) / (s.d : ℤ))).subset
  intro i hi
  change i = _
  have e : h g - s.d*i = n := by
    by_contra hz
    exact hi (show strip h f n (s.act i g) = 0 by rw [strip,s.height,ite_eq_right hz])
  rw [show h g - n = (s.d:ℤ) * i by omega,Int.mul_ediv_cancel_left _ (by exact_mod_cast s.hd.ne')]

lemma window_support (s : Scale h U) (x : space h U) (hx : x ∈ s.window)
    (g : G) (hg : x.val g ≠ 0) : 0 ≤ h g ∧ h g < s.d := by
  by_contra h'
  apply hg
  clear hg
  induction hx using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => rw [Submodule.coe_add,Pi.add_apply,hx,hy,add_zero]
  | smul c x _ hx => rw [Submodule.coe_smul_of_tower,Pi.smul_apply,hx,smul_zero]
  | mem x hx =>
    obtain ⟨e,f,hf,n,hn,hn',rfl⟩ := hx
    rw [p_val hf,strip,ite_eq_right (by omega : h g ≠ n)]

structure Samples (s : Scale h U) (Z : Type) where
  pt : Z → G
  wt : Z → ℝ
  pos : ∀ j, 0 < wt j
  finite : ∀ x : space h U, HasFiniteSupport fun i => x.val (pt i)
  detect : ∀ x : space h U, (∀ i, x.val (pt i) = 0) → x = 0
  perm : ℤ → Equiv.Perm Z
  equiv : ∀ n i, pt (perm n i) = s.act n (pt i)
  same : ∀ n i, wt (perm n i) = wt i

namespace Samples
variable {s : Scale h U} (S : Samples s Z)

def pair (b : G → ℂ) (y : space h U) :=
  ∑' i, (S.wt i : ℂ) * b (S.pt i) * conj (y.val (S.pt i))

lemma pair_sum (b : G → ℂ) (y : space h U) :
    HasSum (fun i => (S.wt i : ℂ) * b (S.pt i) * conj (y.val (S.pt i))) (S.pair b y) := by
  apply Summable.hasSum
  apply summable_of_hasFiniteSupport
  apply (S.finite y).subset
  intro i hi he
  apply hi
  change y.val (S.pt i) = 0 at he
  simp [he]

def form : (G → ℂ) →ₗ[ℂ] (space h U → ℂ) where
  toFun := S.pair
  map_add' := by
    intro b c
    funext y
    apply HasSum.unique (S.pair_sum _ _)
    apply ((S.pair_sum b y).add (S.pair_sum c y)).congr_fun
    intro i
    simp only [Pi.add_apply,mul_add,add_mul]
  map_smul' := by
    intro c b
    funext y
    apply HasSum.unique (S.pair_sum _ _)
    apply ((S.pair_sum b y).mul_left c).congr_fun
    intro i
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

lemma hermitian (x y : space h U) : S.form x.val y = conj (S.form y.val x) := by
  change S.pair _ _ = conj (S.pair _ _)
  rw [pair,pair,Complex.conj_tsum]
  apply tsum_congr
  intro i
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

lemma definite (x : space h U) (hz : S.form x.val x = 0) : x = 0 := by
  apply S.detect
  intro j
  let T := (S.finite x).toFinset
  by_contra hn
  have hj : j ∈ T := (S.finite x).mem_toFinset.mpr hn
  have he : (∑ i ∈ T, S.wt i * ‖x.val (S.pt i)‖ ^ 2) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero,← hz]
    change _ = S.pair _ _
    rw [pair,tsum_eq_sum (s := T)]
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]
    · intro i hi
      have hx : x.val (S.pt i) = 0 := by
        by_contra hv
        exact hi ((S.finite x).mem_toFinset.mpr hv)
      rw [hx,mul_zero,zero_mul]
  have hp := Finset.sum_pos' (s := T) (fun i _ => mul_nonneg (S.pos i).le (sq_nonneg ‖x.val (S.pt i)‖))
    ⟨j,hj,mul_pos (S.pos j) (pow_pos (norm_pos_iff.mpr hn) 2)⟩
  exact hp.ne' he

lemma separates {b : G → ℂ} (hc : ∀ n, strip h b n ∈ space h U)
    (hz : S.form b = 0) : b = 0 := by
  funext g
  let y : space h U := ⟨_,hc (h g)⟩
  have he : S.form y.val y = S.form b y := by
    change S.pair _ _ = S.pair _ _
    apply tsum_congr
    intro i
    by_cases hv : h (S.pt i) = h g <;> simp [y,strip,hv]
  rw [hz] at he
  have hy := S.definite y he
  have hh := congrArg (fun x : space h U => x.val g) hy
  simpa [y,strip] using hh

set_option maxHeartbeats 800000 in
lemma translate (b : G → ℂ) (y : space h U) (n : ℤ) :
    S.form (fun g => b (s.act n g)) y = S.form b (s.t (-n) y) := by
  change S.pair (fun g => b (s.act n g)) y = S.pair b (s.t (-n) y)
  rw [pair,pair,← (S.perm n).tsum_eq (fun i => (S.wt i : ℂ) * b (S.pt i) *
    conj ((s.t (-n) y).val (S.pt i)))]
  apply tsum_congr
  intro i
  change _ = (S.wt (S.perm n i) : ℂ) * b (S.pt (S.perm n i)) *
    conj (y.val (s.act (-n) (S.pt (S.perm n i))))
  rw [S.equiv,S.same,s.plus,neg_add_cancel,s.zero]

end Samples
end
end Packet.Cuspidal