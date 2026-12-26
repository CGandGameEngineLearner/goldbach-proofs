import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxUniform

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy

namespace Sys
variable (S : Sys)

variable {S} (H : S.Lift) (D : S.Moves)
set_option maxHeartbeats 1000000 in
lemma uniform_move {b e t z : ℕ} {L : Tests} (hb : 2 ≤ b) (neg : Bool)
    (ht : cutoff H D (e,b,L) ≤ t) (hz : cutoff H D (e,b,L) ≤ z)
    (hm : (t:ℤ) ≡ z [ZMOD step D (e,b,L)])
    (hp : ∃ p, S.ok b e L (signed neg t) p) :
    ∃ q, S.ok b e L (signed neg z) q := by
  have hd : (t:ℤ) ≡ z [ZMOD D.step (e,b,L)] := hm.of_dvd (by simp [step])
  have hc : (t:ℤ) ≡ z [ZMOD modulus L] := hm.of_dvd (by simp [step])
  have hs : signed neg t ≡ signed neg z [ZMOD modulus L] := by
    cases neg
    · exact hc
    exact hc.neg
  obtain ⟨p,⟨w,hr,hl⟩,hp⟩ := hp
  rw [T_signed] at hl
  have ht' := ht;have hz' := hz
  simp only [cutoff] at ht' hz'
  obtain ⟨hg,ha⟩ := D.move (L:=L) hb (by omega) (by omega) hd
  by_cases hh : Tall (S.B b e L) (w.drop (S.h b e L))
  · obtain ⟨v,q,hq,hc'⟩ := hg hr hh hl
    obtain ⟨i,a,u,rfl,hlen,hu⟩ := tall_cut (h:=2*depth (S.timeCost b e) L) hh
    have hr0 : Reduced (i::a) := (reduced_iff_chain _).mpr
      ((reduced_iff_chain ((i::a)++u)).mp hr).left_of_append
    obtain ⟨s,d,hr',hv,_,hd,hm'⟩ := S.restore L (S.B b e L) hr0 hq
    refine ⟨d,⟨_,hr',by rw [T_signed];exact hd⟩,?_⟩
    let H' := S.movingScale (b:=b) (e:=e) (m:=depth (S.timeCost b e) L) (t:=t) (z:=z) neg
      (by omega) (by omega)
    refine (S.tall_compare (L:=L) (p:=p) (q:=d) H' hlen hu hv hr hr' ?_ ?_
      (congr_extend hs (fun i => (hc' i).trans (hm' i)))).mp hp
    · simp only [T_signed];exact hl
    · simp only [T_signed];exact hd
  obtain ⟨a,i,j,r,u,h1,hij,h2,rfl⟩ := not_tall_decomp hr hh
  by_cases hk : S.Q b e L ≤ r
  · obtain ⟨v,q,hq,hc'⟩ := ha h1 h2 hij hk hr hl
    obtain ⟨s,d,hs',_,hd,hm'⟩ := S.resize L (S.Q b e L) hq
    have hk0 : 0 < S.Q b e L := by unfold Q altMin;omega
    have hr' := (reduced_tailWord_iff (a:=a) (b:=u) hij (hk0.trans_le hk) (hk0.trans_le hs')).mp hr
    refine ⟨d,⟨_,hr',by rw [T_signed];exact hd⟩,?_⟩
    let H' := S.movingScale (b:=b) (e:=e) (t:=t) (z:=z)
      (m:=tailDepth (S.timeCost b e) L (S.h b e L) (S.B b e L+1)) neg (by omega) (by omega)
    refine (S.alt_compare (L:=L) (p:=p) (q:=d) H' h1 h2 hij hk hs' hr hr' ?_ ?_
      (congr_extend hs (fun i => (hc' i).trans (hm' i)))).mp hp
    · simp only [T_signed];exact hl
    · simp only [T_signed];exact hd
  refine short_move H D neg hb hr ?_ ht hz hl hp hs
  simp only [shortLength,List.length_append,alt_length];omega

def periodic : Periodic where
  fiber := S.fiber
  cut := cutoff H D
  step := step D
  pf := S.pr_fiber
  pc := pr_cutoff H D
  ps := pr_step D
  step_pos x := Nat.mul_pos (D.step_pos x) (modulus_pos _)
  move x hb neg _t _z ht hz hm hf :=
    (S.fiber_iff x _).mpr (uniform_move (e:=x.1) (L:=x.2.2) H D hb neg ht hz hm ((S.fiber_iff x _).mp hf))

include H D in
theorem project : ∃ f : Input → Answer, Primrec f ∧ ∀ e b, 2 ≤ b → ∀ L : Tests,
    (∀ l, f (e,b,L) = Sum.inl l → ∀ t, ((∃ p, S.ok b e L t p) ↔ t ∈ l)) ∧
    ∀ a d, f (e,b,L) = Sum.inr (a,d) → d ≠ 0 ∧ ∀ n : ℕ, ∃ p, S.ok b e L (a+d*n) p := by
  refine ⟨(periodic H D).answer,(periodic H D).pr_answer,?_⟩
  intro e b hb L
  obtain ⟨h1,h2⟩ := (periodic H D).answer_spec (e,b,L) hb
  refine ⟨fun l hl t => (S.fiber_iff (e,b,L) t).symm.trans (h1 l hl t),?_⟩
  intro a d hf
  exact ⟨(h2 a d hf).1,fun n => (S.fiber_iff (e,b,L) _).mp ((h2 a d hf).2 n)⟩

include H D in
theorem decide : ∃ f : Input → Bool, Primrec f ∧ ∀ e b, 2 ≤ b → ∀ L : Tests,
    f (e,b,L) = true ↔ ∃ t p, S.ok b e L t p := by
  refine ⟨(periodic H D).decision,(periodic H D).pr_decision,?_⟩
  intro e b hb L
  exact ((periodic H D).decision_spec (e,b,L) hb).trans
    (exists_congr fun t => S.fiber_iff (e,b,L) t)

end Sys

end
end SFD
