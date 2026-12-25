import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Cost

namespace SFB
noncomputable section

structure Quad (N : ℕ) extends Args where
  r : Z
  r' : Z
  gt1 : r'.1 < r.1
  gt2 : r'.2 < r.2
  hs : Cost toArgs N (r+r')
  hp : Cost toArgs N (r*r')

variable {N : ℕ} {Q : Quad N} {n m : ℕ} {a b : Z}

def Rep (Q : Quad N) (n : ℕ) (a : Z) : Prop :=
  N ≤ n ∧ ∃ A B d : Z, Cost Q.toArgs n A ∧ Cost Q.toArgs n B ∧ Cost Q.toArgs n d ∧
    0 < d.1 ∧ 0 < d.2 ∧ d*a = A*Q.r+B

lemma Rep.mono (h : Rep Q n a) (hn : n ≤ m) : Rep Q m a := by
  obtain ⟨h,A,B,d,h1,h2,h3,h4⟩ := h
  exact ⟨h.trans hn,A,B,d,h1.mono hn,h2.mono hn,h3.mono hn,h4⟩

lemma Rep.base (h : N ≤ n) (ha : Cost Q.toArgs n a) : Rep Q n a :=
  ⟨h,0,a,1,Cost.zero _ _,ha,Cost.one _ _,by decide,by decide,by ring⟩
lemma Rep.root (Q : Quad N) : Rep Q N Q.r :=
  ⟨le_rfl,1,0,1,Cost.one _ _,Cost.zero _ _,Cost.one _ _,by decide,by decide,by ring⟩

lemma Rep.div (ha : Rep Q n (b*a)) (hb : Cost Q.toArgs n b) (hb1 : 0 < b.1)
    (hb2 : 0 < b.2) : Rep Q (n+1) a := by
  obtain ⟨hn,A,B,d,h1,h2,h3,h4,h5,h6⟩ := ha
  exact ⟨by omega,A,B,d*b,h1.mono (by omega),h2.mono (by omega),h3.mul hb,mul_pos h4 hb1,
    mul_pos h5 hb2,by rw [mul_assoc,h6]⟩

lemma Rep.add (ha : Rep Q n a) (hb : Rep Q n b) : Rep Q (n+2) (a+b) := by
  obtain ⟨hn,A,B,d,h1,h2,h3,h4,h5,h6⟩ := ha
  obtain ⟨-,U,V,z,k1,k2,k3,k4,k5,k6⟩ := hb
  refine ⟨by omega,A*z+U*d,B*z+V*d,d*z,(h1.mul k3).add (k1.mul h3),(h2.mul k3).add (k2.mul h3),
    (h3.mul k3).mono (by omega),mul_pos h4 k4,mul_pos h5 k5,?_⟩
  linear_combination z*h6 + d*k6

lemma Rep.sub (ha : Rep Q n a) (hb : Rep Q n b) : Rep Q (n+3) (a-b) := by
  obtain ⟨hn,A,B,d,h1,h2,h3,h4,h5,h6⟩ := ha
  obtain ⟨-,U,V,z,k1,k2,k3,k4,k5,k6⟩ := hb
  refine ⟨by omega,A*z-U*d,B*z-V*d,d*z,(h1.mul k3).sub (k1.mul h3),(h2.mul k3).sub (k2.mul h3),
    (h3.mul k3).mono (by omega),mul_pos h4 k4,mul_pos h5 k5,?_⟩
  linear_combination z*h6 - d*k6

lemma Rep.mul (ha : Rep Q n a) (hb : Rep Q n b) : Rep Q (n+4) (a*b) := by
  obtain ⟨hn,A,B,d,h1,h2,h3,h4,h5,h6⟩ := ha
  obtain ⟨-,U,V,z,k1,k2,k3,k4,k5,k6⟩ := hb
  refine ⟨by omega,A*U*(Q.r+Q.r')+(A*V+B*U),B*V-A*U*(Q.r*Q.r'),d*z,?_,?_,
     (h3.mul k3).mono (by omega),mul_pos h4 k4,mul_pos h5 k5,?_⟩
  · exact (((h1.mul k1).mul (Q.hs.mono (by omega))).add ((h1.mul k2).add (h2.mul k1))).mono (by omega)
  · exact ((h2.mul k2).mono (Nat.le_succ _)).sub ((h1.mul k1).mul (Q.hp.mono (by omega)))
  · rw [show d*z*(a*b) = d*a*(z*b) by ring,h6,k6]; ring

lemma Rep.pow (ha : Rep Q n a) (j : ℕ) : Rep Q (n+4*j) (a^j) := by
  induction j with
  | zero => simp; exact Rep.base ha.1 (Cost.one _ _)
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ,← Nat.add_assoc]
    exact ih.mul (ha.mono (by omega))

lemma root_sign (r r' d A B a : ℤ) (hr : r' < r) (hd : 0 < d) (he : d*a = A*r+B) :
    0 < a ↔
    if 0 < A then 0 < A*(r+r')+(B+B) ∨ A*A*(r*r')+A*B*(r+r')+B*B < 0
    else 0 < A*(r+r')+(B+B) ∧ 0 < A*A*(r*r')+A*B*(r+r')+B*B := by
  rw [← mul_pos_iff_of_pos_left hd,he,
    show A*(r+r')+(B+B) = (A*r+B)+(A*r'+B) by ring,
    show A*A*(r*r')+A*B*(r+r')+B*B = (A*r+B)*(A*r'+B) by ring,
    mul_neg_iff,mul_pos_iff]
  split_ifs with h
  · have : A*r'+B < A*r+B := by nlinarith
    omega
  · have : A*r+B ≤ A*r'+B := by nlinarith
    omega

lemma Rep.sign (ha : Rep Q n a) (h : Q.toArgs.Ok (cap (n+4))) : 0 < a.1 ↔ 0 < a.2 := by
  obtain ⟨hn,A,B,d,h1,h2,h3,h4,h5,h6⟩ := ha
  have hA := ((h1.mono (show n ≤ n+4 by omega)).sign h).1
  have hs := Q.hs.mono (show N ≤ n+1 by omega)
  have hS := ((((h1.mul (Q.hs.mono hn)).add (h2.add h2)).mono (by omega)).sign h).1
  have hP := ((((h1.mul h1).mul (Q.hp.mono (by omega))).add ((h1.mul h2).mul hs)).add
    ((h2.mul h2).mono (by omega))).sign h
  rw [root_sign _ _ _ _ _ _ Q.gt1 h4 (congrArg Prod.fst h6),
      root_sign _ _ _ _ _ _ Q.gt2 h5 (congrArg Prod.snd h6)]
  simp only [Prod.fst_add,Prod.fst_mul,Prod.snd_add,Prod.snd_mul] at hP hS
  simp only [hA,hS,hP.1,hP.2]

end
end SFB

