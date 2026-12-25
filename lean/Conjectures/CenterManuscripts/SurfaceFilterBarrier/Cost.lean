import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Monomials

namespace SFB
noncomputable section

abbrev Z := ℤ × ℤ
def both (a : ℤ) : Z := (a,a)
structure Args where
  t : Z
  x : Z
  y : Z
def Args.eval (D : Args) (i : Mono) : Z := D.x ^ i.2.1 * D.y ^ i.2.2 * D.t ^ i.1
def Args.sum (D : Args) (p : Poly) := (p.map fun u => both u.1 * D.eval u.2).sum

def cap (n : ℕ) := 2^(2^n)
lemma cap_gt (n : ℕ) : n < cap n := Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
lemma cap_two (n : ℕ) : 2 ≤ cap n := le_self_pow₀ (by decide) (by positivity)
lemma cap_succ (n : ℕ) : cap (n+1) = cap n * cap n := by
  unfold cap; rw [pow_succ,mul_two,pow_add]
lemma cap_add (n : ℕ) : cap n + cap n ≤ cap (n+1) := by
  rw [cap_succ]; nlinarith [cap_two n]
lemma cap_mono : Monotone cap := monotone_nat_of_le_succ fun n => by have := cap_add n; omega

def Cost (D : Args) (n : ℕ) (a : Z) : Prop :=
  ∃ p : Poly, p.length ≤ cap n ∧ (∀ u ∈ p, |u.1| = 1 ∧ Control (cap n) u.2) ∧ D.sum p = a

variable {D : Args} {n m : ℕ} {a b : Z}
lemma Cost.mono (ha : Cost D n a) (h : n ≤ m) : Cost D m a := by
  obtain ⟨p,hp,hs,e⟩ := ha
  refine ⟨p,hp.trans (cap_mono h),?_,e⟩
  intro u hu
  obtain ⟨h1,h2,h3,h4⟩ := hs u hu
  exact ⟨h1,h2.trans (cap_mono h),h3.trans (cap_mono h),h4.trans (cap_mono h)⟩

lemma Cost.add (ha : Cost D n a) (hb : Cost D n b) : Cost D (n+1) (a+b) := by
  obtain ⟨p,hp,hs,rfl⟩ := ha
  obtain ⟨q,hq,ht,rfl⟩ := hb
  refine ⟨p++q, by rw [List.length_append]; exact (Nat.add_le_add hp hq).trans (cap_add n),?_,
    by simp [Args.sum]⟩
  intro u hu
  obtain ⟨h1,h2,h3,h4⟩ := (List.mem_append.mp hu).elim (hs u) (ht u)
  have := cap_add n
  exact ⟨h1,by unfold Control;omega⟩

def times (u v : Term) : Term := (u.1*v.1,u.2+v.2)
def timesP (p q : Poly) := p.flatMap fun u => q.map (times u)
lemma times_len (p q : Poly) : (timesP p q).length = p.length*q.length := by
  induction p with
  | nil => simp [timesP]
  | cons a p ih => simp [timesP,Nat.add_mul] at ih ⊢; omega

lemma times_sum (D : Args) (p q : Poly) : D.sum (timesP p q) = D.sum p * D.sum q := by
  have step (u : Term) : D.sum (q.map (times u)) = both u.1 * D.eval u.2 * D.sum q := by
    unfold Args.sum
    rw [← List.sum_map_mul_left,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply,times,Args.eval,Prod.fst_add,Prod.snd_add,pow_add,
      show both (u.1*v.1) = both u.1 * both v.1 from rfl]
    ring
  induction p with
  | nil => simp [timesP,Args.sum]
  | cons u p ih =>
    change D.sum (q.map (times u) ++ timesP p q) = _
    rw [show ∀ p q, D.sum (p++q) = D.sum p + D.sum q by simp [Args.sum],step,ih]
    simp [Args.sum,add_mul]

lemma Cost.mul (ha : Cost D n a) (hb : Cost D n b) : Cost D (n+1) (a*b) := by
  obtain ⟨p,hp,hs,rfl⟩ := ha
  obtain ⟨q,hq,ht,rfl⟩ := hb
  refine ⟨timesP p q, by rw [times_len,cap_succ]; exact Nat.mul_le_mul hp hq,?_,times_sum _ _ _⟩
  intro u hu
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  obtain ⟨h1,h2,h3,h4⟩ := hs v hv
  obtain ⟨h5,h6,h7,h8⟩ := ht w hw
  have := cap_add n
  simp only [times,abs_mul,h1,h5,one_mul,true_and,Control,Prod.fst_add,Prod.snd_add]
  omega

lemma Cost.const (D : Args) (i : ℤ) (h : i.natAbs ≤ cap n) : Cost D n (both i) := by
  by_cases he : i = 0
  · subst i; exact ⟨[],by simp,by simp,by simp [Args.sum,show both 0 = 0 from rfl]⟩
  refine ⟨List.replicate i.natAbs (i.sign,0,0,0),by simpa using h,?_,?_⟩
  · intro u hu
    rw [(List.mem_replicate.mp hu).2]
    simp [Control]
    rcases lt_or_gt_of_ne he with h1|h1 <;> simp [Int.sign_eq_one_of_pos,Int.sign_eq_neg_one_of_neg,h1]
  · simp [Args.sum,Args.eval,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    ext <;> simp [both] <;> rw [← Int.natCast_natAbs,mul_comm,Int.sign_mul_natAbs]

lemma Cost.sub (ha : Cost D n a) (hb : Cost D n b) : Cost D (n+2) (a-b) := by
  have hc : Cost D n (-1) := Cost.const D (-1) (by have := cap_two n; simp;omega)
  simpa [sub_eq_add_neg] using (ha.mono (Nat.le_succ n)).add (hc.mul hb)

lemma Cost.vars (D : Args) (n : ℕ) : Cost D n D.t ∧ Cost D n D.x ∧ Cost D n D.y := by
  have h1 : 1 ≤ cap n := by have := cap_two n; omega
  have aux (i : Mono) (h : Control (cap n) i) : Cost D n (D.eval i) :=
    ⟨[(1,i)],h1,by simp [h],by simp [Args.sum,show both 1 = 1 from rfl]⟩
  exact ⟨by simpa [Args.eval] using aux (1,0,0) (by simp [Control,h1]),
    by simpa [Args.eval] using aux (0,1,0) (by simp [Control,h1]),
    by simpa [Args.eval] using aux (0,0,1) (by simp [Control,h1])⟩

def Args.Ok (D : Args) (m : ℕ) :=
  (m:ℤ) < D.t.1 ∧ (m:ℤ) < D.t.2 ∧ 0 < D.x.1 ∧ 0 < D.y.1 ∧ 0 < D.x.2 ∧ 0 < D.y.2 ∧
  Split m D.t.1 D.t.2 D.x.1 D.y.1 D.x.2 D.y.2

lemma Cost.sign (ha : Cost D n a) (h : D.Ok (cap n)) : same a.1 a.2 := by
  obtain ⟨p,hp,hs,rfl⟩ := ha
  obtain ⟨ht,hz,hx,hy,hX,hY,hh⟩ := h
  have aux (q : Poly) : D.sum q =
      (total (val D.t.1 D.x.1 D.y.1) q,total (val D.t.2 D.x.2 D.y.2) q) := by
    induction q with
    | nil => rfl
    | cons u q ih =>
      rw [show D.sum (u::q) = both u.1*D.eval u.2 + D.sum q by simp [Args.sum],ih]
      ext <;> simp [total,both,val,Args.eval]
  rw [aux]
  apply lead p hp (fun u hu => (hs u hu).1)
  · have ht' : 0 < D.t.1 := by omega
    have hz' : 0 < D.t.2 := by omega
    intro u _
    simp only [val]; constructor <;> positivity
  exact fun u hu v hv => val_apart ht hz hx hy hX hY hh _ _ (hs u hu).2 (hs v hv).2

lemma Cost.zero (D : Args) (n : ℕ) : Cost D n 0 := Cost.const D 0 (by simp)
lemma Cost.one (D : Args) (n : ℕ) : Cost D n 1 := Cost.const D 1 (by have := cap_two n; simp;omega)

end
end SFB
