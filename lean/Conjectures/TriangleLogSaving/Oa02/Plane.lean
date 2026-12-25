import Conjectures.TriangleLogSaving.Oa02.Restore
import Conjectures.TriangleLogSaving.Oa02.Split

open Finset
namespace WOa02

abbrev Pt := ℤ × ℤ
abbrev Sub := Finset ℕ
abbrev Zed := Sub × Sub × Sub
abbrev Wt := ℕ → ℝ
def space0 := S1F ×ˢ (S2F ×ˢ S3F)
def F : Sub := {86,177}
def K := Ifix \ F

def val (v : List ℤ) (s : ℤ) (U : Sub) := s - 2 * ∑ x ∈ U, vecGet v x
def vec (v : List ℤ) : Wt := fun x => (vecGet v x : ℝ)
def pr (U : Sub) : Pt := (val leftV 0 U, val rightV 0 U)
def R : Pt := (-9576,9744)
def T : Pt := (22996,13336)
def act (p : Pt) (a b : ℝ) : ℝ := p.1 * a + p.2 * b
def blend (a b : ℝ) : Wt := fun x => vec leftV x * a + vec rightV x * b

def loose (w : Wt) : Prop := (∀ i ∈ K, lin (r0 i) w = 0) ∧ sumsZero w

lemma lin_sub (U : Sub) (w v : Wt) : lin U (fun x => w x - v x) = lin U w - lin U v := by
  simp only [lin_eval, mul_sub, sum_sub_distrib]
lemma lin_add (U : Sub) (w v : Wt) : lin U (fun x => w x + v x) = lin U w + lin U v := by
  simp only [lin_eval, mul_add, sum_add_distrib]
lemma lin_scale (U : Sub) (w : Wt) (c : ℝ) : lin U (fun x => w x * c) = lin U w * c := by
  simp only [lin_eval, sum_mul, mul_assoc]
lemma lin_ext (U : Sub) {w v : Wt} (h : ∀ x ∈ D, w x = v x) : lin U w = lin U v := by
  unfold lin; exact sum_congr rfl fun x hx => by rw [h x hx]
lemma lin_zero (U : Sub) {w : Wt} (h : ∀ x ∈ D, w x = 0) : lin U w = 0 := by
  unfold lin; exact sum_eq_zero fun x hx => by simp [h x hx]

lemma lin_vec (v : List ℤ) (s : ℤ) (hs : ∑ x ∈ D, vecGet v x = s) (U : Sub) (hu : U ⊆ D) :
    lin U (vec v) = (val v s U : ℝ) := by
  have hf : D.filter (fun x => x ∈ U) = U := by
    ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hu h, h⟩⟩
  have h : (∑ x ∈ D, atU U x * vecGet v x) = val v s U := by
    unfold val; rw [← hs, ← hf] -- restore the coefficient set on the left
    rw [hf]
    conv_rhs => rhs; rhs; rw [← hf, sum_filter]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_; unfold atU; split <;> ring
  rw [lin_eval, ← h, Int.cast_sum]; simp only [vec, Int.cast_mul]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32768 in
lemma basisCert : (∑ x ∈ D, vecGet leftV x) = 0 ∧ (∑ x ∈ D, vecGet rightV x) = 0 ∧
    (∑ x ∈ D, vecGet centerV x) = 346 ∧ (∀ x ∈ D, 0 < vecGet centerV x) ∧
    val centerV 346 (r0 86) = 0 ∧ val centerV 346 (r0 177) = 0 ∧
    pr (r0 86) = R ∧ pr (r0 177) = T ∧ (∀ i ∈ K, pr (r0 i) = (0,0)) ∧
    pr (r0 94) + pr (r0 95) = 0 ∧ pr (r0 138) + pr (r0 140) = 0 ∧
    pr (r0 175) + pr (r0 176) = 0 := by decide +kernel

lemma lin_blend (a b : ℝ) (U : Sub) (hu : U ⊆ D) : lin U (blend a b) = act (pr U) a b := by
  unfold blend; rw [lin_add, lin_scale, lin_scale, lin_vec leftV 0 basisCert.1 U hu,
    lin_vec rightV 0 basisCert.2.1 U hu]; rfl
lemma old_blend (a b : ℝ) (i : ℕ) (hi : i ∈ I) : lin (r0 i) (blend a b) = act (pr (r0 i)) a b :=
  lin_blend a b _ (row0_sub i hi)
lemma flip_blend (a b : ℝ) : lin (r0 86) (blend a b) = act R a b ∧ lin (r0 177) (blend a b) = act T a b := by
  obtain ⟨_,_,_,_,_,_,hr,ht,_⟩ := basisCert
  rw [old_blend a b 86 (by decide), old_blend a b 177 (by decide),hr,ht]; exact ⟨rfl,rfl⟩
lemma centerOK : (∀ x ∈ D, 0 < vec centerV x) ∧ lin (r0 86) (vec centerV) = 0 ∧ lin (r0 177) (vec centerV) = 0 := by
  obtain ⟨_,_,hs,hp,hr,ht,_⟩ := basisCert
  refine ⟨fun x hx => by unfold vec; exact_mod_cast hp x hx, ?_⟩
  rw [lin_vec centerV 346 hs _ (row0_sub 86 (by decide)),lin_vec centerV 346 hs _ (row0_sub 177 (by decide)),hr,ht]; simp

lemma blendLoose (a b : ℝ) : loose (blend a b) := by
  obtain ⟨_,_,_,_,_,_,_,_,hk,h1,h2,h3⟩ := basisCert
  have pair (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (h : pr (r0 i) + pr (r0 j) = 0) :
      lin (r0 i) (blend a b) + lin (r0 j) (blend a b) = 0 := by
    rw [old_blend a b i hi,old_blend a b j hj]
    have hadd (p q : Pt) : act p a b + act q a b = act (p+q) a b := by
      simp only [act, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
    rw [hadd,h]; simp [act]
  refine ⟨?_,pair 94 95 (by decide) (by decide) h1,pair 138 140 (by decide) (by decide) h2,
    pair 175 176 (by decide) (by decide) h3⟩
  intro i hi; rw [old_blend a b i (mem_sdiff.mp (mem_sdiff.mp hi).1).1,hk i hi]; simp [act]

lemma independent {a b : ℝ} (hr : act R a b = 0) (ht : act T a b = 0) : a = 0 ∧ b = 0 := by
  norm_num [act,R,T] at hr ht; constructor <;> linarith only [hr,ht]

lemma spanning (w : Wt) (hw : loose w) : ∃ a b, ∀ x ∈ D, w x = blend a b x := by
  let r := lin (r0 86) w
  let t := lin (r0 177) w
  let a := (9744*t - 13336*r) / 351778560
  let b := (22996*r + 9576*t) / 351778560
  have hr : act R a b = r := by norm_num [act,R,a,b]; ring
  have ht : act T a b = t := by norm_num [act,T,a,b]; ring
  have hb := blendLoose a b
  have hz : ∀ x ∈ D, w x - blend a b x = 0 := by
    apply recover (fun x => w x - blend a b x)
    · intro i hi; rw [lin_sub]; by_cases hf : i ∈ F
      · simp only [F,mem_insert,mem_singleton] at hf
        rcases hf with rfl | rfl
        · rw [(flip_blend a b).1, hr]; exact sub_self _
        · rw [(flip_blend a b).2, ht]; exact sub_self _
      · have hi' := mem_sdiff.mpr ⟨hi,hf⟩
        rw [hw.1 i hi',hb.1 i hi',sub_self]
    · simp only [sumsZero,lin_sub]
      exact ⟨by linarith only [hw.2.1,hb.2.1],by linarith only [hw.2.2.1,hb.2.2.1],
        by linarith only [hw.2.2.2,hb.2.2.2]⟩
  exact ⟨a,b,fun x hx => sub_eq_zero.mp (hz x hx)⟩

end WOa02
