import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateSpectral
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateSafe
noncomputable section
namespace FTOD.CD.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical


variable {I : Type} [Fintype I]

def proj (p : Perm I) (k : Result I) (u v : I → Bool) := amp p k u * amp p k v

lemma hop_eq (p : Perm I) (u v : I → Bool) :
    hop p.symm u v = if u ∘ p = v then 1 else 0 := by
  have he : u = v ∘ p.symm ↔ u ∘ p = v := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  simp only [hop,he]

lemma proj_chi (p : Perm I) (u v : I → Bool) :
    (∑ k, proj p k u v * chi p k) = localOp (some p) u v := by
  have he (k : Result I) :
      (amp p k (u ∘ p) * amp p k v + amp p k (u ∘ p.symm) * amp p k v)/2 =
      proj p k u v * chi p k := by
    rw [← add_mul,mul_div_right_comm,amp_eig,proj]
    ring
  simp only [← he, ← sum_div, sum_add_distrib,amp_resolve,localOp]
  have h0 := hop_eq p.symm u v
  rw [Equiv.symm_symm] at h0
  rw [h0,hop_eq p,add_comm]

lemma proj_Q (p : Perm I) (u v : I → Bool) (s : ℂ) :
    (∑ k, (proj p k u v:ℂ) * Q s (label k)) = diag s u v := by
  have he (k : Result I) :
      (proj p k u v:ℂ) * Q s (label k) = (proj p k u v:ℂ) * Q s u := by
    by_cases h : amp p k u = 0
    · simp [h,proj]
    have hq (x : I → Bool) : Q s x = (1+s)^num x := by
      rw [Q,← Finset.prod_filter,prod_const,num]
    rw [hq,hq,label_spec p h]
  rw [sum_congr rfl (fun k _ => he k), ← sum_mul,← Complex.ofReal_sum]
  change ((∑ k, amp p k u * amp p k v:ℝ):ℂ) * _ = _
  rw [amp_resolve]
  split <;> simp [diag, *]

lemma kernel_sum (p : Perm I) (s b : ℂ) (u v : I → Bool) :
    kernel (some p) s b u v =
    ∑ k, (proj p k u v:ℂ) * (Q s (label k) + b * (chi p k:ℂ)) := by
  rw [kernel,← proj_chi,Complex.ofReal_sum]
  simp only [mul_add,sum_add_distrib,proj_Q,Complex.ofReal_mul,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

variable {l : ℕ} {J : Type} [Fintype J] (e : J → I → X l)

abbrev Outcome := (Rem e → Bool) × (J → Result I)

def vec (p : J → Perm I) (k : Outcome e) (u : Col l) : ℝ :=
  if k.1 = side e u then ∏ j, amp (p j) (k.2 j) (bits e u j) else 0

def wt (p : J → Perm I) (k : Outcome e) (u v : Col l) := vec e p k u * vec e p k v

def marks (k : Outcome e) (j : J) := label (k.2 j)
def score (p : J → Perm I) (k : Outcome e) (j : J) := chi (p j) (k.2 j)

lemma outcome_sum (p : J → Perm I) (u v : Col l)
    (b : J → Result I → ℂ) :
    (∑ k : Outcome e, (wt e p k u v:ℂ) * ∏ j, b j (k.2 j)) =
    (if side e u = side e v then (1:ℂ) else 0) *
      ∏ j, ∑ r, (proj (p j) r (bits e u j) (bits e v j):ℂ) * b j r := by
  rw [Fintype.sum_prod_type, sum_comm]
  have hr := Fintype.prod_sum fun j r =>
    (proj (p j) r (bits e u j) (bits e v j):ℂ) * b j r
  rw [hr,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_eq_single (side e u)]
  · by_cases h : side e u = side e v
    · simp only [wt,vec,h,↓reduceIte,one_mul,proj,prod_mul_distrib,
        Complex.ofReal_prod,Complex.ofReal_mul]
    · simp [wt,vec,h]
  · intro a ha
    simp [wt,vec,ha]

lemma outcome_gate (p : J → Perm I) (u v : Col l)
    (s b : J → ℂ) :
    packet e (fun j => some (p j)) s b u v =
      ∑ k : Outcome e, (wt e p k u v:ℂ) *
        ∏ j, (Q (s j) (marks e k j) + b j * (score e p k j:ℂ)) := by
  simpa only [packet,kernel_sum, marks,score] using
    (outcome_sum e p u v (fun j r => Q (s j) (label r) + b j * (chi (p j) r:ℂ))).symm

lemma outcome_one (he : Function.Injective (Function.uncurry e)) (p : J → Perm I)
    (u v : Col l) :
    (∑ k, wt e p k u v) = if u=v then 1 else 0 := by
  have h := outcome_sum e p u v (fun _ _ => 1)
  simp only [prod_const_one,mul_one, ← Complex.ofReal_sum,proj,amp_resolve] at h
  apply Complex.ofReal_injective
  rw [h]
  by_cases heq : u=v
  · subst v; simp
  have hn := mt (split_eq e he u v).mpr heq
  by_cases h0 : side e u = side e v
  · obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, bits e u j = bits e v j from
      fun hk => hn ⟨h0,hk⟩)
    rw [prod_eq_zero (mem_univ j) (by simp [hj]),mul_zero,ite_eq_right heq,Complex.ofReal_zero]
  simp [heq,h0]

end FTOD.CD.Gate
