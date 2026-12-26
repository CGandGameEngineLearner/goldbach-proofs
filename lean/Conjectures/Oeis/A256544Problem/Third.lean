import Conjectures.Oeis.A256544Problem.Tensor

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad

theorem all_directions (v : V) (h : v.mass % 3=2) :
    Live 1 1 v ∧ Live 1 (-1) v ∨
    Live 1 1 v ∧ Live (-1) 1 v ∨
    Live 1 1 v ∧ Live (-1) (-1) v ∨
    Live 1 (-1) v ∧ Live (-1) 1 v ∨
    Live 1 (-1) v ∧ Live (-1) (-1) v ∨
    Live (-1) 1 v ∧ Live (-1) (-1) v := by
  have ht (n : ℤ) : n % 3 = 0 ∧ n^2 % 3=0 ∨ (n % 3=1 ∨ n % 3=2) ∧ n^2 % 3=1 := by
    rw [sq,Int.mul_emod]
    have := Int.emod_nonneg n (show (3:ℤ)≠0 by decide)
    have := Int.emod_lt_of_pos n (show (0:ℤ)<3 by decide)
    interval_cases n % 3 <;> norm_num
  have := ht v.x
  have := ht v.y
  have := ht v.z
  unfold V.mass at h
  simp only [Live,neg_mul,one_mul]
  omega

namespace H
def Multiple (P : H) :=
  (3:ℤ) ∣ P.a ∧ (3:ℤ) ∣ P.b ∧ (3:ℤ) ∣ P.c ∧
  (3:ℤ) ∣ P.x ∧ (3:ℤ) ∣ P.y ∧ (3:ℤ) ∣ P.z

def Central (P : H) :=
  (3:ℤ) ∣ (P.b-P.a) ∧ (3:ℤ) ∣ (P.c-P.a) ∧
  (3:ℤ) ∣ P.x ∧ (3:ℤ) ∣ P.y ∧ (3:ℤ) ∣ P.z

def Linked (P : H) (s t : ℤ) :=
   (3:ℤ) ∣ P.a-P.b-s*t*P.x+t*P.y ∧ (3:ℤ) ∣ P.a-P.c-s*t*P.x+s*P.z ∧
   (3:ℤ) ∣ s*t*P.x+t*P.y+s*P.z

theorem linked {P Q : H} {s t : ℤ} (ht : P.tr=0) (he : P.rot s t=Q.scl 9) : Linked P s t := by
  have ha := congrArg H.a he
  have hb := congrArg H.b he
  have hc := congrArg H.c he
  simp only [rot,flip,bend,scl] at ha hb hc
  have h₁ : P.a-P.b-s*t*P.x+t*P.y = 3*(Q.b-Q.a+s*t*P.x-t*P.y) := by
    linarith only [ha,hb]
  have h₂ : P.a-P.c-s*t*P.x+s*P.z = 3*(Q.c-Q.a+s*t*P.x-s*P.z) := by
    linarith only [ha,hc]
  have h₃ : s*t*P.x+t*P.y+s*P.z = 3*(P.a+P.b+P.c-3*Q.a+3*s*t*P.x-t*P.y-s*P.z-P.a) := by
    unfold tr at ht;linarith only [ha,ht]
  exact ⟨⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩⟩

theorem central {v : V} {P : H} (hv : v.mass % 3=2) (h :
    ∀ s t, Sign s → Sign t → Live s t v → Linked P s t) : P.Central := by
  have h1 : Sign 1 := Or.inl rfl
  have h2 : Sign (-1) := Or.inr rfl
  have ha := h 1 1 h1 h1
  have hb := h 1 (-1) h1 h2
  have hc := h (-1) 1 h2 h1
  have hd := h (-1) (-1) h2 h2
  simp only [Linked,mul_one,one_mul,neg_mul,mul_neg,neg_neg] at ha hb hc hd
  unfold Central
  rcases all_directions v hv with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · have := ha p;have := hb q;clear ha hb hc hd h;omega
  · have := ha p;have := hc q;clear ha hb hc hd h;omega
  · have := ha p;have := hd q;clear ha hb hc hd h;omega
  · have := hb p;have := hc q;clear ha hb hc hd h;omega
  · have := hb p;have := hd q;clear ha hb hc hd h;omega
  · have := hc p;have := hd q;clear ha hb hc hd h;omega

theorem Central.reduce {v : V} {P : H} (h : P.Central) (hv : v.mass % 3=2)
    (he : P.val v=0) : P.Multiple := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  have hd : (3:ℤ) ∣ P.a*v.mass := by
    refine ⟨-(b*v.y^2+c*v.z^2+2*(x*v.y*v.z+y*v.x*v.z+z*v.x*v.y)),?_⟩
    unfold val at he
    unfold V.mass
    linear_combination he - v.y^2*hb - v.z^2*hc - 2*v.y*v.z*hx - 2*v.x*v.z*hy - 2*v.x*v.y*hz
  have hh : (3:ℤ) ∣ P.a := ((prime_mul Nat.prime_three).mp hd).resolve_right (by omega)
  unfold Multiple
  omega

end H
end Triad

namespace Triad

structure Sphere (L : ℤ) (v : V) : Prop where
  mass : v.mass=L
  free : Free v
  split : L % 3=2

variable {L s t : ℤ} {v w : V}

theorem Sphere.next (hv : Sphere L v) (hs : Sign s) (ht : Sign t) (e : swing s t v=sc 3 w) :
    Sphere L w := ⟨(next_mass hs ht e).trans hv.mass,
      next_free hs ht hv.free (hv.mass ▸ hv.split) e,hv.split⟩

def Stable (L : ℤ) (F : V → H) :=
  ∀ v, Sphere L v → ∀ s t, Sign s → Sign t → ∀ w, swing s t v=sc 3 w →
    (F v).rot s t=(F w).scl 9

def Null (L : ℤ) (F : V → H) :=
  ∀ v, Sphere L v → (F v).tr=0 ∧ (F v).val v=0

namespace H
def third (P : H) : H := ⟨P.a/3,P.b/3,P.c/3,P.x/3,P.y/3,P.z/3⟩

theorem reconstruct {P : H} (h : P.Multiple) : P.third.scl 3=P := by
  obtain ⟨ha,hb,hc,hx,hy,hz⟩ := h
  apply H.ext <;> simp only [scl,third] <;> omega

theorem scl_comm (P : H) (a b : ℤ) : (P.scl a).scl b=(P.scl b).scl a := by
  rw [scl_scl,scl_scl,mul_comm]

end H

variable {F : V → H}

theorem Stable.reconstruct (hf : Stable L F) (hn : Null L F) (hv : Sphere L v) :
    (F v).third.scl 3=F v := by
  have hm : v.mass % 3=2 := hv.mass ▸ hv.split
  apply H.reconstruct
  apply H.Central.reduce _ hm (hn v hv).2
  apply H.central hm
  intro s t hs ht hl
  obtain ⟨w,e⟩ := hl.next
  exact H.linked (hn v hv).1 (hf v hv s t hs ht w e)

theorem Stable.third (hf : Stable L F) (hn : Null L F) :
    Stable L (fun v => (F v).third) ∧ Null L (fun v => (F v).third) := by
  constructor
  · intro v hv s t hs ht w e
    apply H.scl_inj _ _ 3 (by decide)
    change ((F v).third.rot s t).scl 3=((F w).third.scl 9).scl 3
    rw [←H.rot_scl,hf.reconstruct hn hv,H.scl_comm _ 9 3,
      hf.reconstruct hn (hv.next hs ht e),hf v hv s t hs ht w e]
  intro v hv
  have hh := hn v hv
  rw [← hf.reconstruct hn hv,H.tr_scl,H.val_scl] at hh
  dsimp
  omega

theorem Stable.vanish {F : V → H} (hf : Stable L F) (hn : Null L F) (hv : Sphere L v) :
    F v=H.unit 0 := by
  by_cases h₀ : (F v).wt=0
  · exact (F v).wt_zero h₀
  obtain ⟨hf',hn'⟩ := hf.third hn
  have hw : (F v).wt=9*(F v).third.wt := by
    have h := congrArg H.wt (hf.reconstruct hn hv)
    rw [H.wt_scl] at h
    linarith
  have hh : (F v).third.wt.toNat < (F v).wt.toNat := by
    have := (F v).wt_lower
    omega
  have hi : (F v).third=H.unit 0 := Stable.vanish hf' hn' hv
  rw [← hf.reconstruct hn hv,hi]
  rfl
termination_by (F v).wt.toNat
decreasing_by exact hh

end Triad

namespace Triad

variable {L s t : ℤ} {v w : V} {F : V → H}

def project (v : V) (P : H) : H :=
  (P.scl (2*v.mass^2)).sub ((H.frame v).ctr.scl (P.val v))

theorem Stable.project (hf : Stable L F)
    (ht : ∀ v, Sphere L v → (F v).tr=0) :
    Stable L (fun v => Triad.project v (F v)) ∧ Null L (fun v => Triad.project v (F v)) := by
  constructor
  · intro v hv s t hs ht w e
    have h := hf v hv s t hs ht w e
    have he := H.next_val _ _ hs ht e h
    dsimp only [Triad.project]
    rw [H.rot_sub,H.rot_scl,H.rot_scl,H.rot_ctr,H.next_frame hs ht e,h,he,
      ←H.scl_ctr, H.scl_sub, H.scl_comm _ 9 _, H.scl_comm _ 9 _,next_mass hs ht e]
  intro v hv
  dsimp only [Triad.project]
  rw [H.tr_sub,H.tr_scl,H.tr_scl,H.tr_ctr,ht v hv,H.val_sub,H.val_scl,H.val_scl,H.val_ctr_frame]
  exact ⟨by ring,by ring⟩

theorem Stable.relation (hf : Stable L F) (ht : ∀ v, Sphere L v → (F v).tr=0)
    (hv : Sphere L v) :
    (F v).scl (2*L^2) = (H.frame v).ctr.scl ((F v).val v) := by
  obtain ⟨hp,hn⟩ := hf.project ht
  have h := hp.vanish hn hv
  simp only [Triad.project,hv.mass,H.sub,H.unit,H.mk.injEq,sub_eq_zero] at h
  exact H.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem prime_pair {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : (p:ℤ) ∣ x*y) (hh : (p:ℤ) ∣ x^2-y^2) :
    (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  have hs {u : ℤ} (e : (p:ℤ) ∣ u^2) : (p:ℤ) ∣ u := by
    rw [sq,prime_mul hp] at e
    exact e.elim id id
  rcases (prime_mul hp).mp h with he|he
  · exact ⟨he,hs (by
      simpa using dvd_sub (he.trans (dvd_pow_self x (show 2≠0 by decide))) hh)⟩
  exact ⟨hs (by simpa using dvd_add hh (he.trans (dvd_pow_self y (show 2≠0 by decide)))),he⟩

theorem prime_content {p : ℕ} (hp : p.Prime) (hv : Free v) (h3 : ¬(p:ℤ) ∣ 3)
    {P : H} {a b : ℤ} (hd : (p:ℤ) ∣ a)
    (h : P.scl a=(H.frame v).ctr.scl b) : (p:ℤ) ∣ b := by
  by_contra hn
  have hdiv (u x : ℤ) (he : a*u=b*(3*x)) : (p:ℤ) ∣ x := by
    have ht := dvd_mul_of_dvd_left hd u
    rw [he] at ht
    exact ((prime_mul hp).mp (((prime_mul hp).mp ht).resolve_left hn)).resolve_left h3
  simp only [H.scl,H.ctr,H.unit,H.sub,H.frame,H.mk.injEq] at h
  obtain ⟨ha,hb,hc,_,hy,hz⟩ := h
  have h₁ := prime_pair hp (hdiv P.z (v.x*v.y) (by linarith only [hz]))
    (hdiv (P.a-P.b) (v.x^2-v.y^2) (by linarith only [ha,hb]))
  have h₂ := prime_pair hp (hdiv P.y (v.x*v.z) (by linarith only [hy]))
    (hdiv (P.a-P.c) (v.x^2-v.z^2) (by linarith only [ha,hc]))
  exact hv p hp ⟨h₁.1,h₁.2,h₂.2⟩

theorem integral_multiple (hv : Free v) {P : H} (a b : ℤ) (ha : 0<a)
    (h3 : ¬(3:ℤ)∣a) (h : P.scl a=(H.frame v).ctr.scl b) :
    ∃ c : ℤ, P=(H.frame v).ctr.scl c := by
  by_cases ht : a=1
  · exact ⟨b,by simpa only [ht,H.scl,one_mul] using h⟩
  have hbig : 1<a.toNat := by omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show a.toNat ≠ 1 by omega)
  have hd' : (p:ℤ) ∣ a := by
    simpa [Int.toNat_of_nonneg ha.le] using (Int.natCast_dvd_natCast.mpr hd)
  have ho : ¬(p:ℤ)∣3 := by
    intro he
    have he' : p ∣ 3 := by exact_mod_cast he
    have hj := (Nat.dvd_prime Nat.prime_three).mp he' |>.resolve_left hp.ne_one
    subst p
    exact h3 hd'
  obtain ⟨d,hd₁⟩ := prime_content hp hv ho hd' h
  obtain ⟨c,hc⟩ := hd'
  have up : (1:ℤ)<p := by exact_mod_cast hp.one_lt
  have cp : 0<c := pos_of_mul_pos_right (hc ▸ ha : 0<(p:ℤ)*c) (by omega)
  have hm : c<a := hc ▸ lt_mul_of_one_lt_left cp up
  have hi : P.scl c=(H.frame v).ctr.scl d := by
    rw [hc,hd₁,←H.scl_scl,←H.scl_scl] at h
    exact H.scl_inj _ _ _ (by omega) h
  have ht' : ¬(3:ℤ) ∣ c := fun hu => h3 (hc ▸ dvd_mul_of_dvd_right hu (p:ℤ))
  exact integral_multiple hv c d cp ht' hi
termination_by a.toNat
decreasing_by omega

theorem Stable.scalar (hf : Stable L F) (ht : ∀ v, Sphere L v → (F v).tr=0)
    (hv : Sphere L v) :
    ∃ c : ℤ, F v = (H.frame v).ctr.scl c := by
  have hi := hv.split
  have h₀ : L≠0 := by omega
  have hq : ¬(3:ℤ) ∣ 2*L^2 := by
    change ¬((3:ℕ):ℤ) ∣ 2*L^2
    rw [sq,prime_mul Nat.prime_three,prime_mul Nat.prime_three]
    omega
  exact integral_multiple hv.free (2*L^2) _ (by positivity) hq (hf.relation ht hv)

end Triad

end A256544ProblemProof
