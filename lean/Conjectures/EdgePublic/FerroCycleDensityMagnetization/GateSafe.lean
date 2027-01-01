import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateFold
noncomputable section
namespace FTOD.CD.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical

variable {l : ℕ} {I J : Type} [Fintype I] [Fintype J] (e : J → I → X l)


def packet (o : J → Option (Perm I)) (s b : J → ℂ) (u v : Col l) : ℂ :=
  (if side e u = side e v then 1 else 0) *
    ∏ j, kernel (o j) (s j) (b j) (bits e u j) (bits e v j)

def collect (β t : ℝ) (o : J → Option (Perm I)) (s b : J → ℂ) : ℂ :=
  (∑ u : Col l, ∑ v : Col l, (Axis.tilted l β t u v:ℂ) * packet e o s b u v) /
    (part l β t : ℂ)

def totalField (t : ℝ) (u : Col l) : ℂ := (Real.exp (t * spinSum u):ℂ)

lemma field_left (t : ℝ) (u : Col l) :
    totalField t u =
      (∏ _x : X l, (Real.exp (t/2) : ℂ)) * (∏ i, tag (Real.exp (-t)) (u i)) := by
  rw [totalField,spinSum,mul_sum,Real.exp_sum,Complex.ofReal_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases u i
  · simp only [spinValue, Bool.false_eq_true,↓reduceIte, tag,← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  · simp only [spinValue,↓reduceIte,tag,mul_one]
    congr 2
    ring

lemma total_eq (he : Function.Injective (Function.uncurry e))
    (β t : ℝ) (o : J → Option (Perm I)) (s b : J → ℂ) (u v : Col l) :
    (Axis.tilted l β t u v:ℂ) * packet e o s b u v =
    (∏ _x : X l, (Real.exp (t/2) : ℂ)) *
      (((exp (spinH l β) u v:ℂ) * rim e (Real.exp (-t)) u v) *
        ∏ j, left (Real.exp (-t)) (bits e u j) *
          kernel (o j) (s j) (b j) (bits e u j) (bits e v j)) := by
  rw [tilted_eq, Complex.ofReal_mul, ← show totalField t u =
    (Real.exp (t * spinSum u):ℂ) from rfl,field_left,split_prod e he (fun i => tag
    (Real.exp (-t)) (u i)),prod_mul_distrib, packet, rim]
  simp only [left,bits,side]
  split <;> ring

theorem collect_ne (he : Function.Injective (Function.uncurry e))
    (hn : 2 ≤ Fintype.card I) {β t : ℝ} (hb : 0 < β) (ht : 0 < t)
    (o : J → Option (Perm I)) (s b : J → ℂ) (ha : ∀ j, Allowed I (s j) (b j)) :
    collect e β t o s b ≠ 0 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hr : ‖(Real.exp (-t):ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    linarith
  have hz := fold_ne _ _ _ (fun j u v =>
    left (Real.exp (-t)) u * kernel (o j) (s j) (b j) u v)
    (start e he hb hr) (fun j g hg => local_ne hg (o j) hr (ha j))
  unfold collect
  refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (part_pos _ hb t).ne')
  simp only [total_eq e he,← Finset.mul_sum]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ =>
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ?_
  simpa only [Fintype.sum_prod_type] using hz

lemma k_none (s b : ℂ) (u v : I → Bool) :
    kernel none s b u v =
    if u=v then Q s u + b * (up univ u:ℂ) else 0 := by
  by_cases h : u=v <;> simp [kernel,diag,localOp,h]

lemma packet_none (he : Function.Injective (Function.uncurry e))
    (s b : J → ℂ) (u v : Col l) :
    packet e (fun _ => none) s b u v =
    if u=v then ∏ j, (Q (s j) (bits e u j) + b j * (up univ (bits e u j):ℂ))
      else 0 := by
  by_cases h : u = v
  · subst v; simp [packet,k_none]
  rw [ite_eq_right h]
  rw [split_eq e he] at h
  by_cases h0 : side e u = side e v
  · obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, bits e u j = bits e v j from
      fun hk => h ⟨h0,hk⟩)
    rw [packet,prod_eq_zero (mem_univ j) (by rw [k_none,ite_eq_right hj]),mul_zero]
  simp [packet,h0]

theorem safe_up (he : Function.Injective (Function.uncurry e)) (hn : 2 ≤ Fintype.card I)
    {β t : ℝ} (hb : 0 < β) (ht : 0 < t) :
    Safe (diagLaw l β t) (fun u j i => u (e j i))
      (fun u j => up univ (fun i => u (e j i))) := by
  intro s b ha
  have h := collect_ne e he hn hb ht (fun _ => none) s b ha
  change Read (diagLaw l β t) (bits e) (fun u j => up univ (bits e u j)) s b ≠ 0
  simpa [collect,Read,diagLaw,packet_none e he,sum_div,div_mul_eq_mul_div] using h

end FTOD.CD.Gate
